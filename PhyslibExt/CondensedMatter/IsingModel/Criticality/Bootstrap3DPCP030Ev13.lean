/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP030Core

/-!
# Parent Even Continuum Chunk 13 for `[103/200,517/1000]x[703/500,176/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp030_ev28_s0_0 :
    pcp030_evBoxOk 28
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_1 :
    pcp030_evBoxOk 28
      ⟨59, 60, 2, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_2 :
    pcp030_evBoxOk 28
      ⟨30, 31, 1, 9, 5, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_3 :
    pcp030_evBoxOk 28
      ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_4 :
    pcp030_evBoxOk 28
      ⟨32, 33, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_5 :
    pcp030_evBoxOk 28
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_6 :
    pcp030_evBoxOk 28
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_7 :
    pcp030_evBoxOk 28
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_8 :
    pcp030_evBoxOk 28
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_9 :
    pcp030_evBoxOk 28
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_10 :
    pcp030_evBoxOk 28
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_11 :
    pcp030_evBoxOk 28
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_12 :
    pcp030_evBoxOk 28
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_13 :
    pcp030_evBoxOk 28
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_14 :
    pcp030_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_15 :
    pcp030_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_16 :
    pcp030_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_17 :
    pcp030_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_18 :
    pcp030_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev28_s0_19 :
    pcp030_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp030_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 60, 2, 10, 4, 0⟩, ⟨30, 31, 1, 9, 5, 1⟩, ⟨31, 32, 1, 9, 4, 1⟩,
   ⟨32, 33, 1, 8, 4, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩,
   ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩,
   ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp030_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      28 48 1 48 1 58 2 pcp030_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev28_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev28_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 28
        58 2 48 1) :=
  pcp030_evenSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp030_ev28_s0_boxes rfl pcp030_ev28_s0_ok

theorem pcp030_ev30_s0_0 :
    pcp030_evBoxOk 30
      ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_1 :
    pcp030_evBoxOk 30
      ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_2 :
    pcp030_evBoxOk 30
      ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_3 :
    pcp030_evBoxOk 30
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_4 :
    pcp030_evBoxOk 30
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_5 :
    pcp030_evBoxOk 30
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_6 :
    pcp030_evBoxOk 30
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_7 :
    pcp030_evBoxOk 30
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_8 :
    pcp030_evBoxOk 30
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_9 :
    pcp030_evBoxOk 30
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_10 :
    pcp030_evBoxOk 30
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_11 :
    pcp030_evBoxOk 30
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_12 :
    pcp030_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_13 :
    pcp030_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_14 :
    pcp030_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_15 :
    pcp030_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_16 :
    pcp030_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev30_s0_17 :
    pcp030_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp030_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 4, 0⟩, ⟨63, 65, 2, 9, 4, 1⟩, ⟨65, 67, 2, 8, 4, 1⟩, ⟨67, 69, 2, 8, 3, 1⟩,
   ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp030_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      30 48 1 192 4 62 2 pcp030_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev30_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev30_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 30
        62 2 192 4) :=
  pcp030_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp030_ev30_s0_boxes rfl pcp030_ev30_s0_ok

theorem pcp030_ev32_s0_0 :
    pcp030_evBoxOk 32
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_1 :
    pcp030_evBoxOk 32
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_2 :
    pcp030_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_3 :
    pcp030_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_4 :
    pcp030_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_5 :
    pcp030_evBoxOk 32
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_6 :
    pcp030_evBoxOk 32
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_7 :
    pcp030_evBoxOk 32
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_8 :
    pcp030_evBoxOk 32
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_9 :
    pcp030_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_10 :
    pcp030_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_11 :
    pcp030_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_12 :
    pcp030_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_13 :
    pcp030_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev32_s0_14 :
    pcp030_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp030_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 4, 1⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩,
   ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 4, 0⟩,
   ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp030_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      32 48 1 48 1 33 1 pcp030_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev32_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 32
        33 1 48 1) :=
  pcp030_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp030_ev32_s0_boxes rfl pcp030_ev32_s0_ok

theorem pcp030_ev34_s0_0 :
    pcp030_evBoxOk 34
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_1 :
    pcp030_evBoxOk 34
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_2 :
    pcp030_evBoxOk 34
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_3 :
    pcp030_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_4 :
    pcp030_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_5 :
    pcp030_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_6 :
    pcp030_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_7 :
    pcp030_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_8 :
    pcp030_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_9 :
    pcp030_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_10 :
    pcp030_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_11 :
    pcp030_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev34_s0_12 :
    pcp030_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev34_s0_boxes : List EvenFastBox :=
  [⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      34 48 1 48 1 35 1 pcp030_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev34_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 34
        35 1 48 1) :=
  pcp030_evenSeg 34 35 1 (by decide) 48 1 (by decide)
    pcp030_ev34_s0_boxes rfl pcp030_ev34_s0_ok

theorem pcp030_ev36_s0_0 :
    pcp030_evBoxOk 36
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_1 :
    pcp030_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_2 :
    pcp030_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_3 :
    pcp030_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_4 :
    pcp030_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_5 :
    pcp030_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_6 :
    pcp030_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_7 :
    pcp030_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_8 :
    pcp030_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_9 :
    pcp030_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev36_s0_10 :
    pcp030_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev36_s0_boxes : List EvenFastBox :=
  [⟨37, 38, 1, 6, 4, 1⟩, ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      36 48 1 48 1 37 1 pcp030_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev36_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 36
        37 1 48 1) :=
  pcp030_evenSeg 36 37 1 (by decide) 48 1 (by decide)
    pcp030_ev36_s0_boxes rfl pcp030_ev36_s0_ok

theorem pcp030_ev38_s0_0 :
    pcp030_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_1 :
    pcp030_evBoxOk 38
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_2 :
    pcp030_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_3 :
    pcp030_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_4 :
    pcp030_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_5 :
    pcp030_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_6 :
    pcp030_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_7 :
    pcp030_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev38_s0_8 :
    pcp030_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      38 48 1 48 1 39 1 pcp030_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev38_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 38
        39 1 48 1) :=
  pcp030_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp030_ev38_s0_boxes rfl pcp030_ev38_s0_ok

theorem pcp030_ev40_s0_0 :
    pcp030_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev40_s0_1 :
    pcp030_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev40_s0_2 :
    pcp030_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev40_s0_3 :
    pcp030_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev40_s0_4 :
    pcp030_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev40_s0_5 :
    pcp030_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev40_s0_6 :
    pcp030_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      40 48 1 48 1 41 1 pcp030_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev40_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 40
        41 1 48 1) :=
  pcp030_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp030_ev40_s0_boxes rfl pcp030_ev40_s0_ok

theorem pcp030_ev42_s0_0 :
    pcp030_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev42_s0_1 :
    pcp030_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev42_s0_2 :
    pcp030_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev42_s0_3 :
    pcp030_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev42_s0_4 :
    pcp030_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      42 48 1 48 1 43 1 pcp030_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev42_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 42
        43 1 48 1) :=
  pcp030_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp030_ev42_s0_boxes rfl pcp030_ev42_s0_ok

theorem pcp030_ev44_s0_0 :
    pcp030_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev44_s0_1 :
    pcp030_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp030_ev44_s0_2 :
    pcp030_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      44 48 1 48 1 45 1 pcp030_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev44_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 44
        45 1 48 1) :=
  pcp030_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp030_ev44_s0_boxes rfl pcp030_ev44_s0_ok

theorem pcp030_ev46_s0_0 :
    pcp030_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp030_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp030_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp030_m11 pcp030_m12 pcp030_m22
      pcp030_m11Col pcp030_m12Col pcp030_m22Col
      pcp030_hsI pcp030_hσI pcp030_heI
      46 48 1 48 1 47 1 pcp030_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp030_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp030_ev46_s0 :
    OnRect 515 517 1406 1408 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 46
        47 1 48 1) :=
  pcp030_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp030_ev46_s0_boxes rfl pcp030_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
