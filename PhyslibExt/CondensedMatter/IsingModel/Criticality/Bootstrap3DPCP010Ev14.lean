/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP010Core

/-!
# Parent Even Continuum Chunk 14 for `[517/1000,5177/10000]x[5593/4000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp010_ev36_s0_0 :
    pcp010_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_1 :
    pcp010_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_2 :
    pcp010_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_3 :
    pcp010_evBoxOk 36
      ⟨77, 78, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_4 :
    pcp010_evBoxOk 36
      ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_5 :
    pcp010_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_6 :
    pcp010_evBoxOk 36
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_7 :
    pcp010_evBoxOk 36
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_8 :
    pcp010_evBoxOk 36
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_9 :
    pcp010_evBoxOk 36
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_10 :
    pcp010_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_11 :
    pcp010_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_12 :
    pcp010_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_13 :
    pcp010_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_14 :
    pcp010_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev36_s0_15 :
    pcp010_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp010_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 4, 0⟩,
   ⟨78, 79, 2, 5, 4, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp010_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      36 48 1 192 4 74 2 pcp010_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev36_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp010_ev36_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 36
        74 2 192 4) :=
  pcp010_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp010_ev36_s0_boxes rfl pcp010_ev36_s0_ok

theorem pcp010_ev38_s0_0 :
    pcp010_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_1 :
    pcp010_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_2 :
    pcp010_evBoxOk 38
      ⟨80, 81, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_3 :
    pcp010_evBoxOk 38
      ⟨81, 82, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_4 :
    pcp010_evBoxOk 38
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_5 :
    pcp010_evBoxOk 38
      ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_6 :
    pcp010_evBoxOk 38
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_7 :
    pcp010_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_8 :
    pcp010_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_9 :
    pcp010_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_10 :
    pcp010_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_11 :
    pcp010_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev38_s0_12 :
    pcp010_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp010_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 4, 0⟩, ⟨81, 82, 2, 4, 4, 0⟩,
   ⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 84, 2, 4, 3, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp010_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      38 48 1 192 4 78 2 pcp010_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev38_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp010_ev38_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 38
        78 2 192 4) :=
  pcp010_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp010_ev38_s0_boxes rfl pcp010_ev38_s0_ok

theorem pcp010_ev40_s0_0 :
    pcp010_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_1 :
    pcp010_evBoxOk 40
      ⟨83, 84, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_2 :
    pcp010_evBoxOk 40
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_3 :
    pcp010_evBoxOk 40
      ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_4 :
    pcp010_evBoxOk 40
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_5 :
    pcp010_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_6 :
    pcp010_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_7 :
    pcp010_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_8 :
    pcp010_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev40_s0_9 :
    pcp010_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp010_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 4, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 86, 2, 3, 3, 0⟩,
   ⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp010_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      40 48 1 192 4 82 2 pcp010_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev40_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp010_ev40_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 40
        82 2 192 4) :=
  pcp010_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp010_ev40_s0_boxes rfl pcp010_ev40_s0_ok

theorem pcp010_ev42_s0_0 :
    pcp010_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev42_s0_1 :
    pcp010_evBoxOk 42
      ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev42_s0_2 :
    pcp010_evBoxOk 42
      ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev42_s0_3 :
    pcp010_evBoxOk 42
      ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev42_s0_4 :
    pcp010_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev42_s0_5 :
    pcp010_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev42_s0_6 :
    pcp010_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp010_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 0⟩, ⟨88, 89, 2, 2, 2, 0⟩, ⟨89, 90, 2, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp010_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      42 48 1 48 1 86 2 pcp010_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev42_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp010_ev42_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 42
        86 2 48 1) :=
  pcp010_evenSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp010_ev42_s0_boxes rfl pcp010_ev42_s0_ok

theorem pcp010_ev44_s0_0 :
    pcp010_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev44_s0_1 :
    pcp010_evBoxOk 44
      ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev44_s0_2 :
    pcp010_evBoxOk 44
      ⟨92, 93, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev44_s0_3 :
    pcp010_evBoxOk 44
      ⟨93, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp010_ev44_s0_4 :
    pcp010_evBoxOk 44
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp010_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 0⟩, ⟨91, 92, 2, 2, 2, 0⟩, ⟨92, 93, 2, 1, 1, 0⟩, ⟨93, 95, 2, 1, 1, 1⟩,
   ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp010_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      44 48 1 96 2 90 2 pcp010_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev44_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev44_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp010_ev44_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 44
        90 2 96 2) :=
  pcp010_evenSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp010_ev44_s0_boxes rfl pcp010_ev44_s0_ok

theorem pcp010_ev46_s0_0 :
    pcp010_evBoxOk 46
      ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp010_ev46_s0_1 :
    pcp010_evBoxOk 46
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp010_ev46_s0_boxes : List EvenFastBox :=
  [⟨94, 95, 2, 1, 1, 0⟩, ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp010_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp010_m11 pcp010_m12 pcp010_m22
      pcp010_m11Col pcp010_m12Col pcp010_m22Col
      pcp010_hsI pcp010_hσI pcp010_heI
      46 48 1 96 2 94 2 pcp010_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev46_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp010_ev46_s0_1 <|
  checkEvenSegFast_nil (by decide)

theorem pcp010_ev46_s0 :
    OnRect 10340 10354 27965 27980 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 46
        94 2 96 2) :=
  pcp010_evenSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp010_ev46_s0_boxes rfl pcp010_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
