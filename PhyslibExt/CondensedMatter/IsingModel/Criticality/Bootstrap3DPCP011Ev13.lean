/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP011Core

/-!
# Parent Even Continuum Chunk 13 for `[517/1000,324/625]x[2793/2000,559/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp011_ev28_s0_0 :
    pcp011_evBoxOk 28
      ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_1 :
    pcp011_evBoxOk 28
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_2 :
    pcp011_evBoxOk 28
      ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_3 :
    pcp011_evBoxOk 28
      ⟨61, 62, 2, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_4 :
    pcp011_evBoxOk 28
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_5 :
    pcp011_evBoxOk 28
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_6 :
    pcp011_evBoxOk 28
      ⟨32, 33, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_7 :
    pcp011_evBoxOk 28
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_8 :
    pcp011_evBoxOk 28
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_9 :
    pcp011_evBoxOk 28
      ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_10 :
    pcp011_evBoxOk 28
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_11 :
    pcp011_evBoxOk 28
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_12 :
    pcp011_evBoxOk 28
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_13 :
    pcp011_evBoxOk 28
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_14 :
    pcp011_evBoxOk 28
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_15 :
    pcp011_evBoxOk 28
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_16 :
    pcp011_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_17 :
    pcp011_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_18 :
    pcp011_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_19 :
    pcp011_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_20 :
    pcp011_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev28_s0_21 :
    pcp011_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp011_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 4, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨60, 61, 2, 9, 3, 1⟩, ⟨61, 62, 2, 9, 4, 0⟩,
   ⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨32, 33, 1, 8, 4, 1⟩, ⟨33, 34, 1, 8, 4, 1⟩,
   ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 4, 0⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩,
   ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 4, 0⟩, ⟨41, 42, 1, 4, 4, 0⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp011_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      28 48 1 48 1 58 2 pcp011_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev28_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev28_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 28
        58 2 48 1) :=
  pcp011_evenSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp011_ev28_s0_boxes rfl pcp011_ev28_s0_ok

theorem pcp011_ev30_s0_0 :
    pcp011_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_1 :
    pcp011_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_2 :
    pcp011_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_3 :
    pcp011_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_4 :
    pcp011_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_5 :
    pcp011_evBoxOk 30
      ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_6 :
    pcp011_evBoxOk 30
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_7 :
    pcp011_evBoxOk 30
      ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_8 :
    pcp011_evBoxOk 30
      ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_9 :
    pcp011_evBoxOk 30
      ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_10 :
    pcp011_evBoxOk 30
      ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_11 :
    pcp011_evBoxOk 30
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_12 :
    pcp011_evBoxOk 30
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_13 :
    pcp011_evBoxOk 30
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_14 :
    pcp011_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_15 :
    pcp011_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_16 :
    pcp011_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_17 :
    pcp011_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_18 :
    pcp011_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev30_s0_19 :
    pcp011_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 69, 2, 8, 4, 1⟩, ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 4, 0⟩,
   ⟨73, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 3, 0⟩, ⟨77, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩,
   ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp011_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      30 48 1 192 4 62 2 pcp011_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev30_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev30_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 30
        62 2 192 4) :=
  pcp011_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp011_ev30_s0_boxes rfl pcp011_ev30_s0_ok

theorem pcp011_ev32_s0_0 :
    pcp011_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_1 :
    pcp011_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_2 :
    pcp011_evBoxOk 32
      ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_3 :
    pcp011_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_4 :
    pcp011_evBoxOk 32
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_5 :
    pcp011_evBoxOk 32
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_6 :
    pcp011_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_7 :
    pcp011_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_8 :
    pcp011_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_9 :
    pcp011_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_10 :
    pcp011_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_11 :
    pcp011_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_12 :
    pcp011_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_13 :
    pcp011_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_14 :
    pcp011_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_15 :
    pcp011_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev32_s0_16 :
    pcp011_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 4, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp011_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      32 48 1 48 1 66 2 pcp011_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev32_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev32_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 32
        66 2 48 1) :=
  pcp011_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp011_ev32_s0_boxes rfl pcp011_ev32_s0_ok

theorem pcp011_ev34_s0_0 :
    pcp011_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_1 :
    pcp011_evBoxOk 34
      ⟨71, 72, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_2 :
    pcp011_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_3 :
    pcp011_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_4 :
    pcp011_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_5 :
    pcp011_evBoxOk 34
      ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_6 :
    pcp011_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_7 :
    pcp011_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_8 :
    pcp011_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_9 :
    pcp011_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_10 :
    pcp011_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_11 :
    pcp011_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_12 :
    pcp011_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev34_s0_13 :
    pcp011_evBoxOk 34
      ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp011_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 4, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 75, 2, 6, 4, 1⟩,
   ⟨75, 77, 2, 6, 4, 0⟩, ⟨77, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩,
   ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩,
   ⟨91, 93, 2, 2, 2, 0⟩, ⟨93, 96, 2, 1, 1, 1⟩]
theorem pcp011_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      34 48 1 96 2 70 2 pcp011_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev34_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 34
        70 2 96 2) :=
  pcp011_evenSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp011_ev34_s0_boxes rfl pcp011_ev34_s0_ok

theorem pcp011_ev36_s0_0 :
    pcp011_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_1 :
    pcp011_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_2 :
    pcp011_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_3 :
    pcp011_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_4 :
    pcp011_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_5 :
    pcp011_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_6 :
    pcp011_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_7 :
    pcp011_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_8 :
    pcp011_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_9 :
    pcp011_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_10 :
    pcp011_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev36_s0_11 :
    pcp011_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 0⟩,
   ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp011_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      36 48 1 48 1 74 2 pcp011_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev36_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 36
        74 2 48 1) :=
  pcp011_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp011_ev36_s0_boxes rfl pcp011_ev36_s0_ok

theorem pcp011_ev38_s0_0 :
    pcp011_evBoxOk 38
      ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_1 :
    pcp011_evBoxOk 38
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_2 :
    pcp011_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_3 :
    pcp011_evBoxOk 38
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_4 :
    pcp011_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_5 :
    pcp011_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_6 :
    pcp011_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_7 :
    pcp011_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev38_s0_8 :
    pcp011_evBoxOk 38
      ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨93, 96, 2, 1, 1, 0⟩]
theorem pcp011_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      38 48 1 96 2 78 2 pcp011_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev38_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 38
        78 2 96 2) :=
  pcp011_evenSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp011_ev38_s0_boxes rfl pcp011_ev38_s0_ok

theorem pcp011_ev40_s0_0 :
    pcp011_evBoxOk 40
      ⟨82, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev40_s0_1 :
    pcp011_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev40_s0_2 :
    pcp011_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev40_s0_3 :
    pcp011_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev40_s0_4 :
    pcp011_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev40_s0_5 :
    pcp011_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev40_s0_6 :
    pcp011_evBoxOk 40
      ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨93, 96, 2, 1, 1, 0⟩]
theorem pcp011_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      40 48 1 96 2 82 2 pcp011_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev40_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 40
        82 2 96 2) :=
  pcp011_evenSeg 40 82 2 (by decide) 96 2 (by decide)
    pcp011_ev40_s0_boxes rfl pcp011_ev40_s0_ok

theorem pcp011_ev42_s0_0 :
    pcp011_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev42_s0_1 :
    pcp011_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev42_s0_2 :
    pcp011_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev42_s0_3 :
    pcp011_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev42_s0_4 :
    pcp011_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp011_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      42 48 1 48 1 43 1 pcp011_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev42_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 42
        43 1 48 1) :=
  pcp011_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp011_ev42_s0_boxes rfl pcp011_ev42_s0_ok

theorem pcp011_ev44_s0_0 :
    pcp011_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp011_ev44_s0_1 :
    pcp011_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp011_ev44_s0_2 :
    pcp011_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp011_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp011_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      44 48 1 48 1 45 1 pcp011_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev44_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 44
        45 1 48 1) :=
  pcp011_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp011_ev44_s0_boxes rfl pcp011_ev44_s0_ok

theorem pcp011_ev46_s0_0 :
    pcp011_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp011_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp011_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp011_m11 pcp011_m12 pcp011_m22
      pcp011_m11Col pcp011_m12Col pcp011_m22Col
      pcp011_hsI pcp011_hσI pcp011_heI
      46 48 1 48 1 47 1 pcp011_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp011_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp011_ev46_s0 :
    OnRect 5170 5184 13965 13975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 46
        47 1 48 1) :=
  pcp011_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp011_ev46_s0_boxes rfl pcp011_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
