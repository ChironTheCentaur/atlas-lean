/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP040Core

/-!
# Parent Even Continuum Chunk 12 for `[1027/2000,103/200]x[101/80,509/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp040_ev26_s0_0 :
    pcp040_evBoxOk 26
      ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_1 :
    pcp040_evBoxOk 26
      ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_2 :
    pcp040_evBoxOk 26
      ⟨28, 29, 1, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_3 :
    pcp040_evBoxOk 26
      ⟨29, 30, 1, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_4 :
    pcp040_evBoxOk 26
      ⟨30, 31, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_5 :
    pcp040_evBoxOk 26
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_6 :
    pcp040_evBoxOk 26
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_7 :
    pcp040_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_8 :
    pcp040_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_9 :
    pcp040_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_10 :
    pcp040_evBoxOk 26
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_11 :
    pcp040_evBoxOk 26
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_12 :
    pcp040_evBoxOk 26
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_13 :
    pcp040_evBoxOk 26
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_14 :
    pcp040_evBoxOk 26
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_15 :
    pcp040_evBoxOk 26
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_16 :
    pcp040_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_17 :
    pcp040_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_18 :
    pcp040_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_19 :
    pcp040_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_20 :
    pcp040_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev26_s0_21 :
    pcp040_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp040_ev26_s0_boxes : List EvenFastBox :=
  [⟨54, 55, 2, 11, 3, 1⟩, ⟨55, 56, 2, 11, 3, 1⟩, ⟨28, 29, 1, 10, 4, 1⟩, ⟨29, 30, 1, 10, 4, 1⟩,
   ⟨30, 31, 1, 9, 4, 1⟩, ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩,
   ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩,
   ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp040_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp040_m11 pcp040_m12 pcp040_m22
      pcp040_m11Col pcp040_m12Col pcp040_m22Col
      pcp040_hsI pcp040_hσI pcp040_heI
      26 48 1 48 1 54 2 pcp040_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev26_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp040_ev26_s0 :
    OnRect 1027 1030 2525 2545 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 26
        54 2 48 1) :=
  pcp040_evenSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp040_ev26_s0_boxes rfl pcp040_ev26_s0_ok

theorem pcp040_ev28_s0_0 :
    pcp040_evBoxOk 28
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_1 :
    pcp040_evBoxOk 28
      ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_2 :
    pcp040_evBoxOk 28
      ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_3 :
    pcp040_evBoxOk 28
      ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_4 :
    pcp040_evBoxOk 28
      ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_5 :
    pcp040_evBoxOk 28
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_6 :
    pcp040_evBoxOk 28
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_7 :
    pcp040_evBoxOk 28
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_8 :
    pcp040_evBoxOk 28
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_9 :
    pcp040_evBoxOk 28
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_10 :
    pcp040_evBoxOk 28
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_11 :
    pcp040_evBoxOk 28
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_12 :
    pcp040_evBoxOk 28
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_13 :
    pcp040_evBoxOk 28
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_14 :
    pcp040_evBoxOk 28
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_15 :
    pcp040_evBoxOk 28
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_16 :
    pcp040_evBoxOk 28
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_17 :
    pcp040_evBoxOk 28
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_18 :
    pcp040_evBoxOk 28
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev28_s0_19 :
    pcp040_evBoxOk 28
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp040_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 61, 2, 10, 4, 1⟩, ⟨61, 63, 2, 9, 3, 1⟩, ⟨63, 65, 2, 9, 3, 1⟩,
   ⟨65, 67, 2, 8, 3, 1⟩, ⟨67, 69, 2, 8, 3, 1⟩, ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩,
   ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩, ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩,
   ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp040_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp040_m11 pcp040_m12 pcp040_m22
      pcp040_m11Col pcp040_m12Col pcp040_m22Col
      pcp040_hsI pcp040_hσI pcp040_heI
      28 48 1 192 4 58 2 pcp040_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev28_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp040_ev28_s0 :
    OnRect 1027 1030 2525 2545 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 28
        58 2 192 4) :=
  pcp040_evenSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp040_ev28_s0_boxes rfl pcp040_ev28_s0_ok

theorem pcp040_ev30_s0_0 :
    pcp040_evBoxOk 30
      ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_1 :
    pcp040_evBoxOk 30
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_2 :
    pcp040_evBoxOk 30
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_3 :
    pcp040_evBoxOk 30
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_4 :
    pcp040_evBoxOk 30
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_5 :
    pcp040_evBoxOk 30
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_6 :
    pcp040_evBoxOk 30
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_7 :
    pcp040_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_8 :
    pcp040_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_9 :
    pcp040_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_10 :
    pcp040_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_11 :
    pcp040_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_12 :
    pcp040_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_13 :
    pcp040_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_14 :
    pcp040_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_15 :
    pcp040_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev30_s0_16 :
    pcp040_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp040_ev30_s0_boxes : List EvenFastBox :=
  [⟨31, 32, 1, 9, 4, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩,
   ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩,
   ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp040_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp040_m11 pcp040_m12 pcp040_m22
      pcp040_m11Col pcp040_m12Col pcp040_m22Col
      pcp040_hsI pcp040_hσI pcp040_heI
      30 48 1 48 1 31 1 pcp040_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev30_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp040_ev30_s0 :
    OnRect 1027 1030 2525 2545 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 30
        31 1 48 1) :=
  pcp040_evenSeg 30 31 1 (by decide) 48 1 (by decide)
    pcp040_ev30_s0_boxes rfl pcp040_ev30_s0_ok

theorem pcp040_ev32_s0_0 :
    pcp040_evBoxOk 32
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_1 :
    pcp040_evBoxOk 32
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_2 :
    pcp040_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_3 :
    pcp040_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_4 :
    pcp040_evBoxOk 32
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_5 :
    pcp040_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_6 :
    pcp040_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_7 :
    pcp040_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_8 :
    pcp040_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_9 :
    pcp040_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_10 :
    pcp040_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_11 :
    pcp040_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_12 :
    pcp040_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_13 :
    pcp040_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp040_ev32_s0_14 :
    pcp040_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp040_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 4, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩,
   ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp040_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp040_m11 pcp040_m12 pcp040_m22
      pcp040_m11Col pcp040_m12Col pcp040_m22Col
      pcp040_hsI pcp040_hσI pcp040_heI
      32 48 1 48 1 33 1 pcp040_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp040_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp040_ev32_s0 :
    OnRect 1027 1030 2525 2545 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 32
        33 1 48 1) :=
  pcp040_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp040_ev32_s0_boxes rfl pcp040_ev32_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
