/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Even Continuum Chunk 14 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_ev34_s0_0 :
    pcp015_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_1 :
    pcp015_evBoxOk 34
      ⟨71, 72, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_2 :
    pcp015_evBoxOk 34
      ⟨36, 37, 1, 6, 5, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_3 :
    pcp015_evBoxOk 34
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_4 :
    pcp015_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_5 :
    pcp015_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_6 :
    pcp015_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_7 :
    pcp015_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_8 :
    pcp015_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_9 :
    pcp015_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_10 :
    pcp015_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_11 :
    pcp015_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_12 :
    pcp015_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev34_s0_13 :
    pcp015_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp015_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 4, 0⟩, ⟨36, 37, 1, 6, 5, 1⟩, ⟨37, 38, 1, 6, 4, 1⟩,
   ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp015_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      34 48 1 48 1 70 2 pcp015_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev34_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 34
        70 2 48 1) :=
  pcp015_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp015_ev34_s0_boxes rfl pcp015_ev34_s0_ok

theorem pcp015_ev36_s0_0 :
    pcp015_evBoxOk 36
      ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_1 :
    pcp015_evBoxOk 36
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_2 :
    pcp015_evBoxOk 36
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_3 :
    pcp015_evBoxOk 36
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_4 :
    pcp015_evBoxOk 36
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_5 :
    pcp015_evBoxOk 36
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_6 :
    pcp015_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_7 :
    pcp015_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_8 :
    pcp015_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_9 :
    pcp015_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_10 :
    pcp015_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev36_s0_11 :
    pcp015_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp015_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩,
   ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp015_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      36 48 1 192 4 74 2 pcp015_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev36_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 36
        74 2 192 4) :=
  pcp015_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp015_ev36_s0_boxes rfl pcp015_ev36_s0_ok

theorem pcp015_ev38_s0_0 :
    pcp015_evBoxOk 38
      ⟨78, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_1 :
    pcp015_evBoxOk 38
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_2 :
    pcp015_evBoxOk 38
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_3 :
    pcp015_evBoxOk 38
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_4 :
    pcp015_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_5 :
    pcp015_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_6 :
    pcp015_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_7 :
    pcp015_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_8 :
    pcp015_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev38_s0_9 :
    pcp015_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp015_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp015_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      38 48 1 192 4 78 2 pcp015_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev38_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 38
        78 2 192 4) :=
  pcp015_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp015_ev38_s0_boxes rfl pcp015_ev38_s0_ok

theorem pcp015_ev40_s0_0 :
    pcp015_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev40_s0_1 :
    pcp015_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev40_s0_2 :
    pcp015_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev40_s0_3 :
    pcp015_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev40_s0_4 :
    pcp015_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev40_s0_5 :
    pcp015_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev40_s0_6 :
    pcp015_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp015_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp015_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      40 48 1 48 1 41 1 pcp015_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev40_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 40
        41 1 48 1) :=
  pcp015_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp015_ev40_s0_boxes rfl pcp015_ev40_s0_ok

theorem pcp015_ev42_s0_0 :
    pcp015_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev42_s0_1 :
    pcp015_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev42_s0_2 :
    pcp015_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev42_s0_3 :
    pcp015_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev42_s0_4 :
    pcp015_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp015_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp015_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      42 48 1 48 1 43 1 pcp015_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev42_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 42
        43 1 48 1) :=
  pcp015_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp015_ev42_s0_boxes rfl pcp015_ev42_s0_ok

theorem pcp015_ev44_s0_0 :
    pcp015_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp015_ev44_s0_1 :
    pcp015_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp015_ev44_s0_2 :
    pcp015_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp015_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp015_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      44 48 1 48 1 45 1 pcp015_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev44_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 44
        45 1 48 1) :=
  pcp015_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp015_ev44_s0_boxes rfl pcp015_ev44_s0_ok

theorem pcp015_ev46_s0_0 :
    pcp015_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp015_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp015_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp015_m11 pcp015_m12 pcp015_m22
      pcp015_m11Col pcp015_m12Col pcp015_m22Col
      pcp015_hsI pcp015_hσI pcp015_heI
      46 48 1 48 1 47 1 pcp015_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp015_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp015_ev46_s0 :
    OnRect 515 517 1386 1388 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 46
        47 1 48 1) :=
  pcp015_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp015_ev46_s0_boxes rfl pcp015_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
