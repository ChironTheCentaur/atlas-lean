/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Even Continuum Chunk 15 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_ev32_s0_0 :
    pcp047_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_1 :
    pcp047_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_2 :
    pcp047_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_3 :
    pcp047_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_4 :
    pcp047_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_5 :
    pcp047_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_6 :
    pcp047_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_7 :
    pcp047_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_8 :
    pcp047_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_9 :
    pcp047_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_10 :
    pcp047_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_11 :
    pcp047_evBoxOk 32
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_12 :
    pcp047_evBoxOk 32
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_13 :
    pcp047_evBoxOk 32
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_14 :
    pcp047_evBoxOk 32
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_15 :
    pcp047_evBoxOk 32
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_16 :
    pcp047_evBoxOk 32
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_17 :
    pcp047_evBoxOk 32
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_18 :
    pcp047_evBoxOk 32
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_19 :
    pcp047_evBoxOk 32
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_20 :
    pcp047_evBoxOk 32
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_21 :
    pcp047_evBoxOk 32
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_22 :
    pcp047_evBoxOk 32
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_23 :
    pcp047_evBoxOk 32
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_24 :
    pcp047_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_25 :
    pcp047_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev32_s0_26 :
    pcp047_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp047_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      32 48 1 48 1 66 2 pcp047_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev32_s0_26 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev32_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 32
        66 2 48 1) :=
  pcp047_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp047_ev32_s0_boxes rfl pcp047_ev32_s0_ok

theorem pcp047_ev34_s0_0 :
    pcp047_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_1 :
    pcp047_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_2 :
    pcp047_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_3 :
    pcp047_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_4 :
    pcp047_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_5 :
    pcp047_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_6 :
    pcp047_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_7 :
    pcp047_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_8 :
    pcp047_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_9 :
    pcp047_evBoxOk 34
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_10 :
    pcp047_evBoxOk 34
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_11 :
    pcp047_evBoxOk 34
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_12 :
    pcp047_evBoxOk 34
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_13 :
    pcp047_evBoxOk 34
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_14 :
    pcp047_evBoxOk 34
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_15 :
    pcp047_evBoxOk 34
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_16 :
    pcp047_evBoxOk 34
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_17 :
    pcp047_evBoxOk 34
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_18 :
    pcp047_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_19 :
    pcp047_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_20 :
    pcp047_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev34_s0_21 :
    pcp047_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp047_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      34 48 1 48 1 70 2 pcp047_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev34_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev34_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 34
        70 2 48 1) :=
  pcp047_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp047_ev34_s0_boxes rfl pcp047_ev34_s0_ok

theorem pcp047_ev36_s0_0 :
    pcp047_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_1 :
    pcp047_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_2 :
    pcp047_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_3 :
    pcp047_evBoxOk 36
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_4 :
    pcp047_evBoxOk 36
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_5 :
    pcp047_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_6 :
    pcp047_evBoxOk 36
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_7 :
    pcp047_evBoxOk 36
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_8 :
    pcp047_evBoxOk 36
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_9 :
    pcp047_evBoxOk 36
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_10 :
    pcp047_evBoxOk 36
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_11 :
    pcp047_evBoxOk 36
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_12 :
    pcp047_evBoxOk 36
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_13 :
    pcp047_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_14 :
    pcp047_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_15 :
    pcp047_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_16 :
    pcp047_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev36_s0_17 :
    pcp047_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp047_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      36 48 1 192 4 74 2 pcp047_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev36_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev36_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 36
        74 2 192 4) :=
  pcp047_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp047_ev36_s0_boxes rfl pcp047_ev36_s0_ok

theorem pcp047_ev38_s0_0 :
    pcp047_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_1 :
    pcp047_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_2 :
    pcp047_evBoxOk 38
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_3 :
    pcp047_evBoxOk 38
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_4 :
    pcp047_evBoxOk 38
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_5 :
    pcp047_evBoxOk 38
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_6 :
    pcp047_evBoxOk 38
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_7 :
    pcp047_evBoxOk 38
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_8 :
    pcp047_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_9 :
    pcp047_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_10 :
    pcp047_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_11 :
    pcp047_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev38_s0_12 :
    pcp047_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp047_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      38 48 1 48 1 78 2 pcp047_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev38_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev38_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 38
        78 2 48 1) :=
  pcp047_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp047_ev38_s0_boxes rfl pcp047_ev38_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
