/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Even Continuum Chunk 15 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_ev34_s0_0 :
    pcp002_evBoxOk 34
      ⟨70, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_1 :
    pcp002_evBoxOk 34
      ⟨71, 72, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_2 :
    pcp002_evBoxOk 34
      ⟨72, 73, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_3 :
    pcp002_evBoxOk 34
      ⟨73, 74, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_4 :
    pcp002_evBoxOk 34
      ⟨74, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_5 :
    pcp002_evBoxOk 34
      ⟨75, 76, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_6 :
    pcp002_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_7 :
    pcp002_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_8 :
    pcp002_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_9 :
    pcp002_evBoxOk 34
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_10 :
    pcp002_evBoxOk 34
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_11 :
    pcp002_evBoxOk 34
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_12 :
    pcp002_evBoxOk 34
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_13 :
    pcp002_evBoxOk 34
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_14 :
    pcp002_evBoxOk 34
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_15 :
    pcp002_evBoxOk 34
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_16 :
    pcp002_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_17 :
    pcp002_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_18 :
    pcp002_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_19 :
    pcp002_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev34_s0_20 :
    pcp002_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp002_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 4, 1⟩, ⟨71, 72, 2, 7, 4, 1⟩, ⟨72, 73, 2, 6, 4, 1⟩, ⟨73, 74, 2, 6, 4, 1⟩,
   ⟨74, 75, 2, 6, 4, 1⟩, ⟨75, 76, 2, 6, 4, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp002_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      34 48 1 48 1 70 2 pcp002_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev34_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev34_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 34
        70 2 48 1) :=
  pcp002_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp002_ev34_s0_boxes rfl pcp002_ev34_s0_ok

theorem pcp002_ev36_s0_0 :
    pcp002_evBoxOk 36
      ⟨74, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_1 :
    pcp002_evBoxOk 36
      ⟨75, 76, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_2 :
    pcp002_evBoxOk 36
      ⟨76, 77, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_3 :
    pcp002_evBoxOk 36
      ⟨77, 78, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_4 :
    pcp002_evBoxOk 36
      ⟨78, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_5 :
    pcp002_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_6 :
    pcp002_evBoxOk 36
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_7 :
    pcp002_evBoxOk 36
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_8 :
    pcp002_evBoxOk 36
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_9 :
    pcp002_evBoxOk 36
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_10 :
    pcp002_evBoxOk 36
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_11 :
    pcp002_evBoxOk 36
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_12 :
    pcp002_evBoxOk 36
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_13 :
    pcp002_evBoxOk 36
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_14 :
    pcp002_evBoxOk 36
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_15 :
    pcp002_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_16 :
    pcp002_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_17 :
    pcp002_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev36_s0_18 :
    pcp002_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp002_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 4, 1⟩, ⟨75, 76, 2, 6, 4, 1⟩, ⟨76, 77, 2, 5, 4, 1⟩, ⟨77, 78, 2, 5, 4, 1⟩,
   ⟨78, 79, 2, 5, 4, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩,
   ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp002_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      36 48 1 192 4 74 2 pcp002_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev36_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev36_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 36
        74 2 192 4) :=
  pcp002_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp002_ev36_s0_boxes rfl pcp002_ev36_s0_ok

theorem pcp002_ev38_s0_0 :
    pcp002_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_1 :
    pcp002_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_2 :
    pcp002_evBoxOk 38
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_3 :
    pcp002_evBoxOk 38
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_4 :
    pcp002_evBoxOk 38
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_5 :
    pcp002_evBoxOk 38
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_6 :
    pcp002_evBoxOk 38
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_7 :
    pcp002_evBoxOk 38
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_8 :
    pcp002_evBoxOk 38
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_9 :
    pcp002_evBoxOk 38
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_10 :
    pcp002_evBoxOk 38
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_11 :
    pcp002_evBoxOk 38
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_12 :
    pcp002_evBoxOk 38
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_13 :
    pcp002_evBoxOk 38
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_14 :
    pcp002_evBoxOk 38
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_15 :
    pcp002_evBoxOk 38
      ⟨93, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev38_s0_16 :
    pcp002_evBoxOk 38
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp002_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 95, 2, 1, 1, 1⟩,
   ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp002_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      38 48 1 96 2 78 2 pcp002_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev38_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev38_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 38
        78 2 96 2) :=
  pcp002_evenSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp002_ev38_s0_boxes rfl pcp002_ev38_s0_ok

theorem pcp002_ev40_s0_0 :
    pcp002_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_1 :
    pcp002_evBoxOk 40
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_2 :
    pcp002_evBoxOk 40
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_3 :
    pcp002_evBoxOk 40
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_4 :
    pcp002_evBoxOk 40
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_5 :
    pcp002_evBoxOk 40
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_6 :
    pcp002_evBoxOk 40
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_7 :
    pcp002_evBoxOk 40
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_8 :
    pcp002_evBoxOk 40
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_9 :
    pcp002_evBoxOk 40
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_10 :
    pcp002_evBoxOk 40
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_11 :
    pcp002_evBoxOk 40
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_12 :
    pcp002_evBoxOk 40
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev40_s0_13 :
    pcp002_evBoxOk 40
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp002_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp002_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      40 48 1 96 2 82 2 pcp002_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev40_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev40_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 40
        82 2 96 2) :=
  pcp002_evenSeg 40 82 2 (by decide) 96 2 (by decide)
    pcp002_ev40_s0_boxes rfl pcp002_ev40_s0_ok

theorem pcp002_ev42_s0_0 :
    pcp002_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_1 :
    pcp002_evBoxOk 42
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_2 :
    pcp002_evBoxOk 42
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_3 :
    pcp002_evBoxOk 42
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_4 :
    pcp002_evBoxOk 42
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_5 :
    pcp002_evBoxOk 42
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_6 :
    pcp002_evBoxOk 42
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_7 :
    pcp002_evBoxOk 42
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_8 :
    pcp002_evBoxOk 42
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev42_s0_9 :
    pcp002_evBoxOk 42
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp002_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp002_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      42 48 1 96 2 86 2 pcp002_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev42_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev42_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 42
        86 2 96 2) :=
  pcp002_evenSeg 42 86 2 (by decide) 96 2 (by decide)
    pcp002_ev42_s0_boxes rfl pcp002_ev42_s0_ok

theorem pcp002_ev44_s0_0 :
    pcp002_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev44_s0_1 :
    pcp002_evBoxOk 44
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev44_s0_2 :
    pcp002_evBoxOk 44
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev44_s0_3 :
    pcp002_evBoxOk 44
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev44_s0_4 :
    pcp002_evBoxOk 44
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev44_s0_5 :
    pcp002_evBoxOk 44
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp002_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp002_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      44 48 1 96 2 90 2 pcp002_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev44_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev44_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev44_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev44_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 44
        90 2 96 2) :=
  pcp002_evenSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp002_ev44_s0_boxes rfl pcp002_ev44_s0_ok

theorem pcp002_ev46_s0_0 :
    pcp002_evBoxOk 46
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp002_ev46_s0_1 :
    pcp002_evBoxOk 46
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp002_ev46_s0_boxes : List EvenFastBox :=
  [⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp002_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp002_m11 pcp002_m12 pcp002_m22
      pcp002_m11Col pcp002_m12Col pcp002_m22Col
      pcp002_hsI pcp002_hσI pcp002_heI
      46 48 1 96 2 94 2 pcp002_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev46_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp002_ev46_s0_1 <|
  checkEvenSegFast_nil (by decide)

theorem pcp002_ev46_s0 :
    OnRect 515 517 1394 1396 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 46
        94 2 96 2) :=
  pcp002_evenSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp002_ev46_s0_boxes rfl pcp002_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
