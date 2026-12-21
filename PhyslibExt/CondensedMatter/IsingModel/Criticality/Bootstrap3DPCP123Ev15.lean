/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Even Continuum Chunk 15 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_ev32_s0_0 :
    pcp123_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_1 :
    pcp123_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_2 :
    pcp123_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_3 :
    pcp123_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_4 :
    pcp123_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_5 :
    pcp123_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_6 :
    pcp123_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_7 :
    pcp123_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_8 :
    pcp123_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_9 :
    pcp123_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_10 :
    pcp123_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_11 :
    pcp123_evBoxOk 32
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_12 :
    pcp123_evBoxOk 32
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_13 :
    pcp123_evBoxOk 32
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_14 :
    pcp123_evBoxOk 32
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_15 :
    pcp123_evBoxOk 32
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_16 :
    pcp123_evBoxOk 32
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_17 :
    pcp123_evBoxOk 32
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_18 :
    pcp123_evBoxOk 32
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_19 :
    pcp123_evBoxOk 32
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_20 :
    pcp123_evBoxOk 32
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_21 :
    pcp123_evBoxOk 32
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_22 :
    pcp123_evBoxOk 32
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_23 :
    pcp123_evBoxOk 32
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_24 :
    pcp123_evBoxOk 32
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_25 :
    pcp123_evBoxOk 32
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_26 :
    pcp123_evBoxOk 32
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_27 :
    pcp123_evBoxOk 32
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_28 :
    pcp123_evBoxOk 32
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev32_s0_29 :
    pcp123_evBoxOk 32
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp123_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp123_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp123_m11 pcp123_m12 pcp123_m22
      pcp123_m11Col pcp123_m12Col pcp123_m22Col
      pcp123_hsI pcp123_hσI pcp123_heI
      32 48 1 96 2 66 2 pcp123_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev32_s0_29 <|
  checkEvenSegFast_nil (by decide)

theorem pcp123_ev32_s0 :
    OnRect 8240 8256 22010 22035 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 32
        66 2 96 2) :=
  pcp123_evenSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp123_ev32_s0_boxes rfl pcp123_ev32_s0_ok

theorem pcp123_ev34_s0_0 :
    pcp123_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_1 :
    pcp123_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_2 :
    pcp123_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_3 :
    pcp123_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_4 :
    pcp123_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_5 :
    pcp123_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_6 :
    pcp123_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_7 :
    pcp123_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_8 :
    pcp123_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_9 :
    pcp123_evBoxOk 34
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_10 :
    pcp123_evBoxOk 34
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_11 :
    pcp123_evBoxOk 34
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_12 :
    pcp123_evBoxOk 34
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_13 :
    pcp123_evBoxOk 34
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_14 :
    pcp123_evBoxOk 34
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_15 :
    pcp123_evBoxOk 34
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_16 :
    pcp123_evBoxOk 34
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_17 :
    pcp123_evBoxOk 34
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_18 :
    pcp123_evBoxOk 34
      ⟨88, 89, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_19 :
    pcp123_evBoxOk 34
      ⟨89, 90, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_20 :
    pcp123_evBoxOk 34
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_21 :
    pcp123_evBoxOk 34
      ⟨91, 92, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_22 :
    pcp123_evBoxOk 34
      ⟨92, 93, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_23 :
    pcp123_evBoxOk 34
      ⟨93, 94, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_24 :
    pcp123_evBoxOk 34
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev34_s0_25 :
    pcp123_evBoxOk 34
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp123_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 3, 1⟩,
   ⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨88, 89, 2, 2, 2, 1⟩, ⟨89, 90, 2, 2, 2, 1⟩,
   ⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 92, 2, 2, 2, 1⟩, ⟨92, 93, 2, 1, 1, 1⟩, ⟨93, 94, 2, 1, 1, 1⟩,
   ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp123_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp123_m11 pcp123_m12 pcp123_m22
      pcp123_m11Col pcp123_m12Col pcp123_m22Col
      pcp123_hsI pcp123_hσI pcp123_heI
      34 48 1 96 2 70 2 pcp123_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev34_s0_25 <|
  checkEvenSegFast_nil (by decide)

theorem pcp123_ev34_s0 :
    OnRect 8240 8256 22010 22035 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 34
        70 2 96 2) :=
  pcp123_evenSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp123_ev34_s0_boxes rfl pcp123_ev34_s0_ok

theorem pcp123_ev36_s0_0 :
    pcp123_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_1 :
    pcp123_evBoxOk 36
      ⟨75, 76, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_2 :
    pcp123_evBoxOk 36
      ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_3 :
    pcp123_evBoxOk 36
      ⟨77, 78, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_4 :
    pcp123_evBoxOk 36
      ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_5 :
    pcp123_evBoxOk 36
      ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_6 :
    pcp123_evBoxOk 36
      ⟨80, 81, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_7 :
    pcp123_evBoxOk 36
      ⟨81, 82, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_8 :
    pcp123_evBoxOk 36
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_9 :
    pcp123_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_10 :
    pcp123_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_11 :
    pcp123_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_12 :
    pcp123_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_13 :
    pcp123_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev36_s0_14 :
    pcp123_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp123_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 4, 0⟩, ⟨76, 77, 2, 5, 4, 0⟩, ⟨77, 78, 2, 5, 4, 0⟩,
   ⟨78, 79, 2, 5, 4, 0⟩, ⟨79, 80, 2, 5, 4, 0⟩, ⟨80, 81, 2, 4, 4, 0⟩, ⟨81, 82, 2, 4, 4, 0⟩,
   ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp123_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp123_m11 pcp123_m12 pcp123_m22
      pcp123_m11Col pcp123_m12Col pcp123_m22Col
      pcp123_hsI pcp123_hσI pcp123_heI
      36 48 1 48 1 74 2 pcp123_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev36_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp123_ev36_s0 :
    OnRect 8240 8256 22010 22035 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 36
        74 2 48 1) :=
  pcp123_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp123_ev36_s0_boxes rfl pcp123_ev36_s0_ok

theorem pcp123_ev38_s0_0 :
    pcp123_evBoxOk 38
      ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_1 :
    pcp123_evBoxOk 38
      ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_2 :
    pcp123_evBoxOk 38
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_3 :
    pcp123_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_4 :
    pcp123_evBoxOk 38
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_5 :
    pcp123_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_6 :
    pcp123_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_7 :
    pcp123_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_8 :
    pcp123_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_9 :
    pcp123_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev38_s0_10 :
    pcp123_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp123_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 4, 0⟩, ⟨79, 80, 2, 5, 4, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 83, 2, 4, 4, 1⟩,
   ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩,
   ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp123_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp123_m11 pcp123_m12 pcp123_m22
      pcp123_m11Col pcp123_m12Col pcp123_m22Col
      pcp123_hsI pcp123_hσI pcp123_heI
      38 48 1 192 4 78 2 pcp123_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev38_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp123_ev38_s0 :
    OnRect 8240 8256 22010 22035 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 38
        78 2 192 4) :=
  pcp123_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp123_ev38_s0_boxes rfl pcp123_ev38_s0_ok

theorem pcp123_ev40_s0_0 :
    pcp123_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_1 :
    pcp123_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_2 :
    pcp123_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_3 :
    pcp123_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_4 :
    pcp123_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_5 :
    pcp123_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_6 :
    pcp123_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp123_ev40_s0_7 :
    pcp123_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp123_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp123_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp123_m11 pcp123_m12 pcp123_m22
      pcp123_m11Col pcp123_m12Col pcp123_m22Col
      pcp123_hsI pcp123_hσI pcp123_heI
      40 48 1 192 4 82 2 pcp123_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp123_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp123_ev40_s0 :
    OnRect 8240 8256 22010 22035 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 40
        82 2 192 4) :=
  pcp123_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp123_ev40_s0_boxes rfl pcp123_ev40_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
