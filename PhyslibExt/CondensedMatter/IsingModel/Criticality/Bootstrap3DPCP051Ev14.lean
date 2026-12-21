/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Even Continuum Chunk 14 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_ev34_s0_0 :
    pcp051_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_1 :
    pcp051_evBoxOk 34
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_2 :
    pcp051_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_3 :
    pcp051_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_4 :
    pcp051_evBoxOk 34
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_5 :
    pcp051_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_6 :
    pcp051_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_7 :
    pcp051_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_8 :
    pcp051_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_9 :
    pcp051_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_10 :
    pcp051_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_11 :
    pcp051_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_12 :
    pcp051_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev34_s0_13 :
    pcp051_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 4, 1⟩,
   ⟨77, 79, 2, 5, 4, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp051_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      34 48 1 192 4 70 2 pcp051_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev34_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 34
        70 2 192 4) :=
  pcp051_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp051_ev34_s0_boxes rfl pcp051_ev34_s0_ok

theorem pcp051_ev36_s0_0 :
    pcp051_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_1 :
    pcp051_evBoxOk 36
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_2 :
    pcp051_evBoxOk 36
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_3 :
    pcp051_evBoxOk 36
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_4 :
    pcp051_evBoxOk 36
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_5 :
    pcp051_evBoxOk 36
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_6 :
    pcp051_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_7 :
    pcp051_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_8 :
    pcp051_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_9 :
    pcp051_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_10 :
    pcp051_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev36_s0_11 :
    pcp051_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩,
   ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp051_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      36 48 1 192 4 74 2 pcp051_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev36_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 36
        74 2 192 4) :=
  pcp051_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp051_ev36_s0_boxes rfl pcp051_ev36_s0_ok

theorem pcp051_ev38_s0_0 :
    pcp051_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_1 :
    pcp051_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_2 :
    pcp051_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_3 :
    pcp051_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_4 :
    pcp051_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_5 :
    pcp051_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_6 :
    pcp051_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_7 :
    pcp051_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev38_s0_8 :
    pcp051_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp051_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      38 48 1 48 1 39 1 pcp051_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev38_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 38
        39 1 48 1) :=
  pcp051_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp051_ev38_s0_boxes rfl pcp051_ev38_s0_ok

theorem pcp051_ev40_s0_0 :
    pcp051_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev40_s0_1 :
    pcp051_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev40_s0_2 :
    pcp051_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev40_s0_3 :
    pcp051_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev40_s0_4 :
    pcp051_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev40_s0_5 :
    pcp051_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev40_s0_6 :
    pcp051_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp051_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      40 48 1 48 1 41 1 pcp051_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev40_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 40
        41 1 48 1) :=
  pcp051_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp051_ev40_s0_boxes rfl pcp051_ev40_s0_ok

theorem pcp051_ev42_s0_0 :
    pcp051_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev42_s0_1 :
    pcp051_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev42_s0_2 :
    pcp051_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev42_s0_3 :
    pcp051_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev42_s0_4 :
    pcp051_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp051_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      42 48 1 48 1 43 1 pcp051_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev42_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 42
        43 1 48 1) :=
  pcp051_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp051_ev42_s0_boxes rfl pcp051_ev42_s0_ok

theorem pcp051_ev44_s0_0 :
    pcp051_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev44_s0_1 :
    pcp051_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp051_ev44_s0_2 :
    pcp051_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp051_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      44 48 1 48 1 45 1 pcp051_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev44_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 44
        45 1 48 1) :=
  pcp051_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp051_ev44_s0_boxes rfl pcp051_ev44_s0_ok

theorem pcp051_ev46_s0_0 :
    pcp051_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp051_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp051_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp051_m11 pcp051_m12 pcp051_m22
      pcp051_m11Col pcp051_m12Col pcp051_m22Col
      pcp051_hsI pcp051_hσI pcp051_heI
      46 48 1 48 1 47 1 pcp051_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp051_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp051_ev46_s0 :
    OnRect 4108 4120 10956 10991 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 46
        47 1 48 1) :=
  pcp051_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp051_ev46_s0_boxes rfl pcp051_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
