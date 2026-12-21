/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Even Continuum Chunk 14 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_ev30_s0_0 :
    pcp090_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_1 :
    pcp090_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_2 :
    pcp090_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_3 :
    pcp090_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_4 :
    pcp090_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_5 :
    pcp090_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_6 :
    pcp090_evBoxOk 30
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_7 :
    pcp090_evBoxOk 30
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_8 :
    pcp090_evBoxOk 30
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_9 :
    pcp090_evBoxOk 30
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_10 :
    pcp090_evBoxOk 30
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_11 :
    pcp090_evBoxOk 30
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_12 :
    pcp090_evBoxOk 30
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_13 :
    pcp090_evBoxOk 30
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_14 :
    pcp090_evBoxOk 30
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_15 :
    pcp090_evBoxOk 30
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_16 :
    pcp090_evBoxOk 30
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_17 :
    pcp090_evBoxOk 30
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_18 :
    pcp090_evBoxOk 30
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_19 :
    pcp090_evBoxOk 30
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_20 :
    pcp090_evBoxOk 30
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_21 :
    pcp090_evBoxOk 30
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_22 :
    pcp090_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_23 :
    pcp090_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_24 :
    pcp090_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_25 :
    pcp090_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_26 :
    pcp090_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev30_s0_27 :
    pcp090_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp090_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      30 48 1 192 4 62 2 pcp090_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev30_s0_27 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev30_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 30
        62 2 192 4) :=
  pcp090_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp090_ev30_s0_boxes rfl pcp090_ev30_s0_ok

theorem pcp090_ev32_s0_0 :
    pcp090_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_1 :
    pcp090_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_2 :
    pcp090_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_3 :
    pcp090_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_4 :
    pcp090_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_5 :
    pcp090_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_6 :
    pcp090_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_7 :
    pcp090_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_8 :
    pcp090_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_9 :
    pcp090_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_10 :
    pcp090_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_11 :
    pcp090_evBoxOk 32
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_12 :
    pcp090_evBoxOk 32
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_13 :
    pcp090_evBoxOk 32
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_14 :
    pcp090_evBoxOk 32
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_15 :
    pcp090_evBoxOk 32
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_16 :
    pcp090_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_17 :
    pcp090_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_18 :
    pcp090_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_19 :
    pcp090_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_20 :
    pcp090_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev32_s0_21 :
    pcp090_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp090_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      32 48 1 48 1 66 2 pcp090_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev32_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev32_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 32
        66 2 48 1) :=
  pcp090_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp090_ev32_s0_boxes rfl pcp090_ev32_s0_ok

theorem pcp090_ev34_s0_0 :
    pcp090_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_1 :
    pcp090_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_2 :
    pcp090_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_3 :
    pcp090_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_4 :
    pcp090_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_5 :
    pcp090_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_6 :
    pcp090_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_7 :
    pcp090_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_8 :
    pcp090_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_9 :
    pcp090_evBoxOk 34
      ⟨79, 81, 2, 5, 5, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_10 :
    pcp090_evBoxOk 34
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_11 :
    pcp090_evBoxOk 34
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_12 :
    pcp090_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_13 :
    pcp090_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_14 :
    pcp090_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_15 :
    pcp090_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_16 :
    pcp090_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev34_s0_17 :
    pcp090_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 5, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp090_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      34 48 1 192 4 70 2 pcp090_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev34_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev34_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 34
        70 2 192 4) :=
  pcp090_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp090_ev34_s0_boxes rfl pcp090_ev34_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
