/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Even Continuum Chunk 15 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_ev32_s0_0 :
    pcp017_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_1 :
    pcp017_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_2 :
    pcp017_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_3 :
    pcp017_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_4 :
    pcp017_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_5 :
    pcp017_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_6 :
    pcp017_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_7 :
    pcp017_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_8 :
    pcp017_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_9 :
    pcp017_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_10 :
    pcp017_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_11 :
    pcp017_evBoxOk 32
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_12 :
    pcp017_evBoxOk 32
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_13 :
    pcp017_evBoxOk 32
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_14 :
    pcp017_evBoxOk 32
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_15 :
    pcp017_evBoxOk 32
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_16 :
    pcp017_evBoxOk 32
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_17 :
    pcp017_evBoxOk 32
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_18 :
    pcp017_evBoxOk 32
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_19 :
    pcp017_evBoxOk 32
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_20 :
    pcp017_evBoxOk 32
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_21 :
    pcp017_evBoxOk 32
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_22 :
    pcp017_evBoxOk 32
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_23 :
    pcp017_evBoxOk 32
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_24 :
    pcp017_evBoxOk 32
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_25 :
    pcp017_evBoxOk 32
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_26 :
    pcp017_evBoxOk 32
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_27 :
    pcp017_evBoxOk 32
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_28 :
    pcp017_evBoxOk 32
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev32_s0_29 :
    pcp017_evBoxOk 32
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp017_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp017_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp017_m11 pcp017_m12 pcp017_m22
      pcp017_m11Col pcp017_m12Col pcp017_m22Col
      pcp017_hsI pcp017_hσI pcp017_heI
      32 48 1 96 2 66 2 pcp017_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev32_s0_29 <|
  checkEvenSegFast_nil (by decide)

theorem pcp017_ev32_s0 :
    OnRect 10340 10368 27670 27745 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 32
        66 2 96 2) :=
  pcp017_evenSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp017_ev32_s0_boxes rfl pcp017_ev32_s0_ok

theorem pcp017_ev34_s0_0 :
    pcp017_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_1 :
    pcp017_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_2 :
    pcp017_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_3 :
    pcp017_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_4 :
    pcp017_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_5 :
    pcp017_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_6 :
    pcp017_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_7 :
    pcp017_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_8 :
    pcp017_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_9 :
    pcp017_evBoxOk 34
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_10 :
    pcp017_evBoxOk 34
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_11 :
    pcp017_evBoxOk 34
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_12 :
    pcp017_evBoxOk 34
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_13 :
    pcp017_evBoxOk 34
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_14 :
    pcp017_evBoxOk 34
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_15 :
    pcp017_evBoxOk 34
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_16 :
    pcp017_evBoxOk 34
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_17 :
    pcp017_evBoxOk 34
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_18 :
    pcp017_evBoxOk 34
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_19 :
    pcp017_evBoxOk 34
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_20 :
    pcp017_evBoxOk 34
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_21 :
    pcp017_evBoxOk 34
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_22 :
    pcp017_evBoxOk 34
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_23 :
    pcp017_evBoxOk 34
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_24 :
    pcp017_evBoxOk 34
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev34_s0_25 :
    pcp017_evBoxOk 34
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp017_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp017_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp017_m11 pcp017_m12 pcp017_m22
      pcp017_m11Col pcp017_m12Col pcp017_m22Col
      pcp017_hsI pcp017_hσI pcp017_heI
      34 48 1 96 2 70 2 pcp017_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev34_s0_25 <|
  checkEvenSegFast_nil (by decide)

theorem pcp017_ev34_s0 :
    OnRect 10340 10368 27670 27745 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 34
        70 2 96 2) :=
  pcp017_evenSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp017_ev34_s0_boxes rfl pcp017_ev34_s0_ok

theorem pcp017_ev36_s0_0 :
    pcp017_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_1 :
    pcp017_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_2 :
    pcp017_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_3 :
    pcp017_evBoxOk 36
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_4 :
    pcp017_evBoxOk 36
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_5 :
    pcp017_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_6 :
    pcp017_evBoxOk 36
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_7 :
    pcp017_evBoxOk 36
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_8 :
    pcp017_evBoxOk 36
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_9 :
    pcp017_evBoxOk 36
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_10 :
    pcp017_evBoxOk 36
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_11 :
    pcp017_evBoxOk 36
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_12 :
    pcp017_evBoxOk 36
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_13 :
    pcp017_evBoxOk 36
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_14 :
    pcp017_evBoxOk 36
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_15 :
    pcp017_evBoxOk 36
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_16 :
    pcp017_evBoxOk 36
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_17 :
    pcp017_evBoxOk 36
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_18 :
    pcp017_evBoxOk 36
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_19 :
    pcp017_evBoxOk 36
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_20 :
    pcp017_evBoxOk 36
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp017_ev36_s0_21 :
    pcp017_evBoxOk 36
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp017_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp017_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp017_m11 pcp017_m12 pcp017_m22
      pcp017_m11Col pcp017_m12Col pcp017_m22Col
      pcp017_hsI pcp017_hσI pcp017_heI
      36 48 1 96 2 74 2 pcp017_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp017_ev36_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp017_ev36_s0 :
    OnRect 10340 10368 27670 27745 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 36
        74 2 96 2) :=
  pcp017_evenSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp017_ev36_s0_boxes rfl pcp017_ev36_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
