/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Even Continuum Chunk 12 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_ev32_s0_0 :
    pcp024_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_1 :
    pcp024_evBoxOk 32
      ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_2 :
    pcp024_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_3 :
    pcp024_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_4 :
    pcp024_evBoxOk 32
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_5 :
    pcp024_evBoxOk 32
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_6 :
    pcp024_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_7 :
    pcp024_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_8 :
    pcp024_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_9 :
    pcp024_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_10 :
    pcp024_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_11 :
    pcp024_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_12 :
    pcp024_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_13 :
    pcp024_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_14 :
    pcp024_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_15 :
    pcp024_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev32_s0_16 :
    pcp024_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp024_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 4, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp024_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      32 48 1 48 1 66 2 pcp024_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev32_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev32_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 32
        66 2 48 1) :=
  pcp024_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp024_ev32_s0_boxes rfl pcp024_ev32_s0_ok

theorem pcp024_ev34_s0_0 :
    pcp024_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_1 :
    pcp024_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_2 :
    pcp024_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_3 :
    pcp024_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_4 :
    pcp024_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_5 :
    pcp024_evBoxOk 34
      ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_6 :
    pcp024_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_7 :
    pcp024_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_8 :
    pcp024_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_9 :
    pcp024_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_10 :
    pcp024_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_11 :
    pcp024_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_12 :
    pcp024_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev34_s0_13 :
    pcp024_evBoxOk 34
      ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp024_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 75, 2, 6, 4, 1⟩,
   ⟨75, 77, 2, 6, 4, 0⟩, ⟨77, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩,
   ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩,
   ⟨91, 93, 2, 2, 2, 0⟩, ⟨93, 96, 2, 1, 1, 1⟩]
theorem pcp024_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      34 48 1 96 2 70 2 pcp024_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev34_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 34
        70 2 96 2) :=
  pcp024_evenSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp024_ev34_s0_boxes rfl pcp024_ev34_s0_ok

theorem pcp024_ev36_s0_0 :
    pcp024_evBoxOk 36
      ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_1 :
    pcp024_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_2 :
    pcp024_evBoxOk 36
      ⟨38, 39, 1, 5, 5, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_3 :
    pcp024_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_4 :
    pcp024_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_5 :
    pcp024_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_6 :
    pcp024_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_7 :
    pcp024_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_8 :
    pcp024_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_9 :
    pcp024_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_10 :
    pcp024_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev36_s0_11 :
    pcp024_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp024_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 4, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨38, 39, 1, 5, 5, 1⟩, ⟨39, 40, 1, 5, 4, 0⟩,
   ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp024_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      36 48 1 48 1 74 2 pcp024_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev36_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 36
        74 2 48 1) :=
  pcp024_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp024_ev36_s0_boxes rfl pcp024_ev36_s0_ok

theorem pcp024_ev38_s0_0 :
    pcp024_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_1 :
    pcp024_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_2 :
    pcp024_evBoxOk 38
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_3 :
    pcp024_evBoxOk 38
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_4 :
    pcp024_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_5 :
    pcp024_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_6 :
    pcp024_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_7 :
    pcp024_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_8 :
    pcp024_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev38_s0_9 :
    pcp024_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp024_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp024_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      38 48 1 48 1 78 2 pcp024_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev38_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 38
        78 2 48 1) :=
  pcp024_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp024_ev38_s0_boxes rfl pcp024_ev38_s0_ok

theorem pcp024_ev40_s0_0 :
    pcp024_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev40_s0_1 :
    pcp024_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev40_s0_2 :
    pcp024_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev40_s0_3 :
    pcp024_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev40_s0_4 :
    pcp024_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev40_s0_5 :
    pcp024_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev40_s0_6 :
    pcp024_evBoxOk 40
      ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp024_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨93, 96, 2, 1, 1, 0⟩]
theorem pcp024_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      40 48 1 96 2 82 2 pcp024_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev40_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 40
        82 2 96 2) :=
  pcp024_evenSeg 40 82 2 (by decide) 96 2 (by decide)
    pcp024_ev40_s0_boxes rfl pcp024_ev40_s0_ok

theorem pcp024_ev42_s0_0 :
    pcp024_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev42_s0_1 :
    pcp024_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev42_s0_2 :
    pcp024_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev42_s0_3 :
    pcp024_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev42_s0_4 :
    pcp024_evBoxOk 42
      ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp024_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨93, 96, 2, 1, 1, 1⟩]
theorem pcp024_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      42 48 1 96 2 86 2 pcp024_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev42_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 42
        86 2 96 2) :=
  pcp024_evenSeg 42 86 2 (by decide) 96 2 (by decide)
    pcp024_ev42_s0_boxes rfl pcp024_ev42_s0_ok

theorem pcp024_ev44_s0_0 :
    pcp024_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp024_ev44_s0_1 :
    pcp024_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp024_ev44_s0_2 :
    pcp024_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp024_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp024_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      44 48 1 48 1 45 1 pcp024_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev44_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 44
        45 1 48 1) :=
  pcp024_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp024_ev44_s0_boxes rfl pcp024_ev44_s0_ok

theorem pcp024_ev46_s0_0 :
    pcp024_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp024_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp024_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp024_m11 pcp024_m12 pcp024_m22
      pcp024_m11Col pcp024_m12Col pcp024_m22Col
      pcp024_hsI pcp024_hσI pcp024_heI
      46 48 1 48 1 47 1 pcp024_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp024_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp024_ev46_s0 :
    OnRect 5170 5177 13970 13980 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 46
        47 1 48 1) :=
  pcp024_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp024_ev46_s0_boxes rfl pcp024_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
