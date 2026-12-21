/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Even Continuum Chunk 13 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_ev28_s0_0 :
    pcp051_evBoxOk 28
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_1 :
    pcp051_evBoxOk 28
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_2 :
    pcp051_evBoxOk 28
      ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_3 :
    pcp051_evBoxOk 28
      ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_4 :
    pcp051_evBoxOk 28
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_5 :
    pcp051_evBoxOk 28
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_6 :
    pcp051_evBoxOk 28
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_7 :
    pcp051_evBoxOk 28
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_8 :
    pcp051_evBoxOk 28
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_9 :
    pcp051_evBoxOk 28
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_10 :
    pcp051_evBoxOk 28
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_11 :
    pcp051_evBoxOk 28
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_12 :
    pcp051_evBoxOk 28
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_13 :
    pcp051_evBoxOk 28
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_14 :
    pcp051_evBoxOk 28
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_15 :
    pcp051_evBoxOk 28
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_16 :
    pcp051_evBoxOk 28
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_17 :
    pcp051_evBoxOk 28
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_18 :
    pcp051_evBoxOk 28
      ⟨38, 39, 1, 5, 5, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_19 :
    pcp051_evBoxOk 28
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_20 :
    pcp051_evBoxOk 28
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_21 :
    pcp051_evBoxOk 28
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_22 :
    pcp051_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_23 :
    pcp051_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_24 :
    pcp051_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_25 :
    pcp051_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_26 :
    pcp051_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev28_s0_27 :
    pcp051_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨60, 61, 2, 9, 3, 1⟩, ⟨61, 62, 2, 9, 3, 1⟩,
   ⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨38, 39, 1, 5, 5, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩,
   ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp051_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      28 48 1 48 1 58 2 pcp051_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev28_s0_27 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev28_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 28
        58 2 48 1) :=
  pcp051_evenSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp051_ev28_s0_boxes rfl pcp051_ev28_s0_ok

theorem pcp051_ev30_s0_0 :
    pcp051_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_1 :
    pcp051_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_2 :
    pcp051_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_3 :
    pcp051_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_4 :
    pcp051_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_5 :
    pcp051_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_6 :
    pcp051_evBoxOk 30
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_7 :
    pcp051_evBoxOk 30
      ⟨69, 71, 2, 7, 5, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_8 :
    pcp051_evBoxOk 30
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_9 :
    pcp051_evBoxOk 30
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_10 :
    pcp051_evBoxOk 30
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_11 :
    pcp051_evBoxOk 30
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_12 :
    pcp051_evBoxOk 30
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_13 :
    pcp051_evBoxOk 30
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_14 :
    pcp051_evBoxOk 30
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_15 :
    pcp051_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_16 :
    pcp051_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_17 :
    pcp051_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_18 :
    pcp051_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_19 :
    pcp051_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev30_s0_20 :
    pcp051_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 71, 2, 7, 5, 1⟩,
   ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 1⟩,
   ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩,
   ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp051_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      30 48 1 192 4 62 2 pcp051_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev30_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev30_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 30
        62 2 192 4) :=
  pcp051_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp051_ev30_s0_boxes rfl pcp051_ev30_s0_ok

theorem pcp051_ev32_s0_0 :
    pcp051_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_1 :
    pcp051_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_2 :
    pcp051_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_3 :
    pcp051_evBoxOk 32
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_4 :
    pcp051_evBoxOk 32
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_5 :
    pcp051_evBoxOk 32
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_6 :
    pcp051_evBoxOk 32
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_7 :
    pcp051_evBoxOk 32
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_8 :
    pcp051_evBoxOk 32
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_9 :
    pcp051_evBoxOk 32
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_10 :
    pcp051_evBoxOk 32
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_11 :
    pcp051_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_12 :
    pcp051_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_13 :
    pcp051_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_14 :
    pcp051_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_15 :
    pcp051_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev32_s0_16 :
    pcp051_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 71, 2, 7, 4, 1⟩,
   ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 1⟩,
   ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩,
   ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp051_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      32 48 1 192 4 66 2 pcp051_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev32_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev32_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 32
        66 2 192 4) :=
  pcp051_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp051_ev32_s0_boxes rfl pcp051_ev32_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
