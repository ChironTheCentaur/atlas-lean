/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP065Core

/-!
# Parent Even Continuum Chunk 11 for `[5177/10000,324/625]x[174/125,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp065_ev30_s0_0 :
    pcp065_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_1 :
    pcp065_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_2 :
    pcp065_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_3 :
    pcp065_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_4 :
    pcp065_evBoxOk 30
      ⟨33, 34, 1, 8, 5, 1⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_5 :
    pcp065_evBoxOk 30
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_6 :
    pcp065_evBoxOk 30
      ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_7 :
    pcp065_evBoxOk 30
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_8 :
    pcp065_evBoxOk 30
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_9 :
    pcp065_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_10 :
    pcp065_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_11 :
    pcp065_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_12 :
    pcp065_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_13 :
    pcp065_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_14 :
    pcp065_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_15 :
    pcp065_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_16 :
    pcp065_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_17 :
    pcp065_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev30_s0_18 :
    pcp065_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨64, 65, 2, 8, 3, 0⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨33, 34, 1, 8, 5, 1⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 4, 0⟩, ⟨36, 37, 1, 6, 4, 0⟩,
   ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp065_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      30 48 1 48 1 62 2 pcp065_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev30_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev30_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 30
        62 2 48 1) :=
  pcp065_evenSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp065_ev30_s0_boxes rfl pcp065_ev30_s0_ok

theorem pcp065_ev32_s0_0 :
    pcp065_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_1 :
    pcp065_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_2 :
    pcp065_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_3 :
    pcp065_evBoxOk 32
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_4 :
    pcp065_evBoxOk 32
      ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_5 :
    pcp065_evBoxOk 32
      ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_6 :
    pcp065_evBoxOk 32
      ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_7 :
    pcp065_evBoxOk 32
      ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_8 :
    pcp065_evBoxOk 32
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_9 :
    pcp065_evBoxOk 32
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_10 :
    pcp065_evBoxOk 32
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_11 :
    pcp065_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_12 :
    pcp065_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_13 :
    pcp065_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_14 :
    pcp065_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_15 :
    pcp065_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev32_s0_16 :
    pcp065_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 71, 2, 7, 4, 1⟩,
   ⟨71, 73, 2, 7, 4, 0⟩, ⟨73, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 3, 0⟩, ⟨77, 79, 2, 5, 3, 0⟩,
   ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩,
   ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp065_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      32 48 1 192 4 66 2 pcp065_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev32_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev32_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 32
        66 2 192 4) :=
  pcp065_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp065_ev32_s0_boxes rfl pcp065_ev32_s0_ok

theorem pcp065_ev34_s0_0 :
    pcp065_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_1 :
    pcp065_evBoxOk 34
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_2 :
    pcp065_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_3 :
    pcp065_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_4 :
    pcp065_evBoxOk 34
      ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_5 :
    pcp065_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_6 :
    pcp065_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_7 :
    pcp065_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_8 :
    pcp065_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_9 :
    pcp065_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_10 :
    pcp065_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_11 :
    pcp065_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_12 :
    pcp065_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev34_s0_13 :
    pcp065_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 4, 0⟩,
   ⟨77, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp065_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      34 48 1 192 4 70 2 pcp065_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev34_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 34
        70 2 192 4) :=
  pcp065_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp065_ev34_s0_boxes rfl pcp065_ev34_s0_ok

theorem pcp065_ev36_s0_0 :
    pcp065_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_1 :
    pcp065_evBoxOk 36
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_2 :
    pcp065_evBoxOk 36
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_3 :
    pcp065_evBoxOk 36
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_4 :
    pcp065_evBoxOk 36
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_5 :
    pcp065_evBoxOk 36
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_6 :
    pcp065_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_7 :
    pcp065_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_8 :
    pcp065_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_9 :
    pcp065_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_10 :
    pcp065_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev36_s0_11 :
    pcp065_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 77, 2, 6, 4, 0⟩, ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩,
   ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp065_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      36 48 1 192 4 74 2 pcp065_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev36_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 36
        74 2 192 4) :=
  pcp065_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp065_ev36_s0_boxes rfl pcp065_ev36_s0_ok

theorem pcp065_ev38_s0_0 :
    pcp065_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_1 :
    pcp065_evBoxOk 38
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_2 :
    pcp065_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_3 :
    pcp065_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_4 :
    pcp065_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_5 :
    pcp065_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_6 :
    pcp065_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_7 :
    pcp065_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev38_s0_8 :
    pcp065_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp065_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      38 48 1 48 1 39 1 pcp065_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev38_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 38
        39 1 48 1) :=
  pcp065_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp065_ev38_s0_boxes rfl pcp065_ev38_s0_ok

theorem pcp065_ev40_s0_0 :
    pcp065_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev40_s0_1 :
    pcp065_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev40_s0_2 :
    pcp065_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev40_s0_3 :
    pcp065_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev40_s0_4 :
    pcp065_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev40_s0_5 :
    pcp065_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev40_s0_6 :
    pcp065_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp065_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      40 48 1 48 1 41 1 pcp065_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev40_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 40
        41 1 48 1) :=
  pcp065_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp065_ev40_s0_boxes rfl pcp065_ev40_s0_ok

theorem pcp065_ev42_s0_0 :
    pcp065_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev42_s0_1 :
    pcp065_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev42_s0_2 :
    pcp065_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev42_s0_3 :
    pcp065_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev42_s0_4 :
    pcp065_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp065_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      42 48 1 48 1 43 1 pcp065_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev42_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 42
        43 1 48 1) :=
  pcp065_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp065_ev42_s0_boxes rfl pcp065_ev42_s0_ok

theorem pcp065_ev44_s0_0 :
    pcp065_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev44_s0_1 :
    pcp065_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp065_ev44_s0_2 :
    pcp065_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp065_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      44 48 1 48 1 45 1 pcp065_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev44_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 44
        45 1 48 1) :=
  pcp065_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp065_ev44_s0_boxes rfl pcp065_ev44_s0_ok

theorem pcp065_ev46_s0_0 :
    pcp065_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp065_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp065_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp065_m11 pcp065_m12 pcp065_m22
      pcp065_m11Col pcp065_m12Col pcp065_m22Col
      pcp065_hsI pcp065_hσI pcp065_heI
      46 48 1 48 1 47 1 pcp065_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp065_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp065_ev46_s0 :
    OnRect 5177 5184 13920 13925 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp065_alpha 48 1 46
        47 1 48 1) :=
  pcp065_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp065_ev46_s0_boxes rfl pcp065_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
