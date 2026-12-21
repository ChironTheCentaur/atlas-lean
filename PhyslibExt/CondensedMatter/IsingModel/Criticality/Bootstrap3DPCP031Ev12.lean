/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP031Core

/-!
# Parent Even Continuum Chunk 12 for `[5177/10000,324/625]x[2797/2000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp031_ev32_s0_0 :
    pcp031_evBoxOk 32
      ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_1 :
    pcp031_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_2 :
    pcp031_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_3 :
    pcp031_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_4 :
    pcp031_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_5 :
    pcp031_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_6 :
    pcp031_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_7 :
    pcp031_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_8 :
    pcp031_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_9 :
    pcp031_evBoxOk 32
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_10 :
    pcp031_evBoxOk 32
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_11 :
    pcp031_evBoxOk 32
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_12 :
    pcp031_evBoxOk 32
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_13 :
    pcp031_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_14 :
    pcp031_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_15 :
    pcp031_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_16 :
    pcp031_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_17 :
    pcp031_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev32_s0_18 :
    pcp031_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 4, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 4, 1⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 0⟩,
   ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp031_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      32 48 1 48 1 66 2 pcp031_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev32_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev32_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 32
        66 2 48 1) :=
  pcp031_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp031_ev32_s0_boxes rfl pcp031_ev32_s0_ok

theorem pcp031_ev34_s0_0 :
    pcp031_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_1 :
    pcp031_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_2 :
    pcp031_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_3 :
    pcp031_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_4 :
    pcp031_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_5 :
    pcp031_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_6 :
    pcp031_evBoxOk 34
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_7 :
    pcp031_evBoxOk 34
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_8 :
    pcp031_evBoxOk 34
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_9 :
    pcp031_evBoxOk 34
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_10 :
    pcp031_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_11 :
    pcp031_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_12 :
    pcp031_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_13 :
    pcp031_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_14 :
    pcp031_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev34_s0_15 :
    pcp031_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 1⟩, ⟨79, 81, 2, 5, 4, 1⟩,
   ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp031_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      34 48 1 192 4 70 2 pcp031_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev34_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev34_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 34
        70 2 192 4) :=
  pcp031_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp031_ev34_s0_boxes rfl pcp031_ev34_s0_ok

theorem pcp031_ev36_s0_0 :
    pcp031_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_1 :
    pcp031_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_2 :
    pcp031_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_3 :
    pcp031_evBoxOk 36
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_4 :
    pcp031_evBoxOk 36
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_5 :
    pcp031_evBoxOk 36
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_6 :
    pcp031_evBoxOk 36
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_7 :
    pcp031_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_8 :
    pcp031_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_9 :
    pcp031_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_10 :
    pcp031_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_11 :
    pcp031_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev36_s0_12 :
    pcp031_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 79, 2, 5, 4, 1⟩,
   ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩,
   ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp031_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      36 48 1 192 4 74 2 pcp031_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev36_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev36_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 36
        74 2 192 4) :=
  pcp031_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp031_ev36_s0_boxes rfl pcp031_ev36_s0_ok

theorem pcp031_ev38_s0_0 :
    pcp031_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_1 :
    pcp031_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_2 :
    pcp031_evBoxOk 38
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_3 :
    pcp031_evBoxOk 38
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_4 :
    pcp031_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_5 :
    pcp031_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_6 :
    pcp031_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_7 :
    pcp031_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_8 :
    pcp031_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev38_s0_9 :
    pcp031_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp031_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      38 48 1 48 1 78 2 pcp031_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev38_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 38
        78 2 48 1) :=
  pcp031_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp031_ev38_s0_boxes rfl pcp031_ev38_s0_ok

theorem pcp031_ev40_s0_0 :
    pcp031_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_1 :
    pcp031_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_2 :
    pcp031_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_3 :
    pcp031_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_4 :
    pcp031_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_5 :
    pcp031_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_6 :
    pcp031_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev40_s0_7 :
    pcp031_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp031_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      40 48 1 192 4 82 2 pcp031_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev40_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 40
        82 2 192 4) :=
  pcp031_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp031_ev40_s0_boxes rfl pcp031_ev40_s0_ok

theorem pcp031_ev42_s0_0 :
    pcp031_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev42_s0_1 :
    pcp031_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev42_s0_2 :
    pcp031_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev42_s0_3 :
    pcp031_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev42_s0_4 :
    pcp031_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp031_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      42 48 1 48 1 43 1 pcp031_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev42_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 42
        43 1 48 1) :=
  pcp031_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp031_ev42_s0_boxes rfl pcp031_ev42_s0_ok

theorem pcp031_ev44_s0_0 :
    pcp031_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp031_ev44_s0_1 :
    pcp031_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp031_ev44_s0_2 :
    pcp031_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp031_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      44 48 1 48 1 45 1 pcp031_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev44_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 44
        45 1 48 1) :=
  pcp031_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp031_ev44_s0_boxes rfl pcp031_ev44_s0_ok

theorem pcp031_ev46_s0_0 :
    pcp031_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp031_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp031_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp031_m11 pcp031_m12 pcp031_m22
      pcp031_m11Col pcp031_m12Col pcp031_m22Col
      pcp031_hsI pcp031_hσI pcp031_heI
      46 48 1 48 1 47 1 pcp031_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp031_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp031_ev46_s0 :
    OnRect 5177 5184 13985 13990 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 46
        47 1 48 1) :=
  pcp031_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp031_ev46_s0_boxes rfl pcp031_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
