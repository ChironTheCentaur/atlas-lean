/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP126Core

/-!
# Parent Even Continuum Chunk 12 for `[5177/10000,324/625]x[2783/2000,174/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp126_ev32_s0_0 :
    pcp126_evBoxOk 32
      ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_1 :
    pcp126_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_2 :
    pcp126_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_3 :
    pcp126_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_4 :
    pcp126_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_5 :
    pcp126_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_6 :
    pcp126_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_7 :
    pcp126_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_8 :
    pcp126_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_9 :
    pcp126_evBoxOk 32
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_10 :
    pcp126_evBoxOk 32
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_11 :
    pcp126_evBoxOk 32
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_12 :
    pcp126_evBoxOk 32
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_13 :
    pcp126_evBoxOk 32
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_14 :
    pcp126_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_15 :
    pcp126_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_16 :
    pcp126_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_17 :
    pcp126_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_18 :
    pcp126_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev32_s0_19 :
    pcp126_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 4, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 1⟩, ⟨79, 81, 2, 5, 4, 1⟩,
   ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp126_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      32 48 1 192 4 66 2 pcp126_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev32_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev32_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 32
        66 2 192 4) :=
  pcp126_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp126_ev32_s0_boxes rfl pcp126_ev32_s0_ok

theorem pcp126_ev34_s0_0 :
    pcp126_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_1 :
    pcp126_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_2 :
    pcp126_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_3 :
    pcp126_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_4 :
    pcp126_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_5 :
    pcp126_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_6 :
    pcp126_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_7 :
    pcp126_evBoxOk 34
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_8 :
    pcp126_evBoxOk 34
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_9 :
    pcp126_evBoxOk 34
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_10 :
    pcp126_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_11 :
    pcp126_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_12 :
    pcp126_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_13 :
    pcp126_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_14 :
    pcp126_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev34_s0_15 :
    pcp126_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩,
   ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp126_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      34 48 1 48 1 70 2 pcp126_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev34_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev34_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 34
        70 2 48 1) :=
  pcp126_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp126_ev34_s0_boxes rfl pcp126_ev34_s0_ok

theorem pcp126_ev36_s0_0 :
    pcp126_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_1 :
    pcp126_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_2 :
    pcp126_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_3 :
    pcp126_evBoxOk 36
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_4 :
    pcp126_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_5 :
    pcp126_evBoxOk 36
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_6 :
    pcp126_evBoxOk 36
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_7 :
    pcp126_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_8 :
    pcp126_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_9 :
    pcp126_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_10 :
    pcp126_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_11 :
    pcp126_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev36_s0_12 :
    pcp126_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp126_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      36 48 1 48 1 74 2 pcp126_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev36_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev36_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 36
        74 2 48 1) :=
  pcp126_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp126_ev36_s0_boxes rfl pcp126_ev36_s0_ok

theorem pcp126_ev38_s0_0 :
    pcp126_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_1 :
    pcp126_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_2 :
    pcp126_evBoxOk 38
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_3 :
    pcp126_evBoxOk 38
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_4 :
    pcp126_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_5 :
    pcp126_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_6 :
    pcp126_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_7 :
    pcp126_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_8 :
    pcp126_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev38_s0_9 :
    pcp126_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp126_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      38 48 1 48 1 78 2 pcp126_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev38_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 38
        78 2 48 1) :=
  pcp126_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp126_ev38_s0_boxes rfl pcp126_ev38_s0_ok

theorem pcp126_ev40_s0_0 :
    pcp126_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_1 :
    pcp126_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_2 :
    pcp126_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_3 :
    pcp126_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_4 :
    pcp126_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_5 :
    pcp126_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_6 :
    pcp126_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev40_s0_7 :
    pcp126_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp126_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      40 48 1 192 4 82 2 pcp126_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev40_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 40
        82 2 192 4) :=
  pcp126_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp126_ev40_s0_boxes rfl pcp126_ev40_s0_ok

theorem pcp126_ev42_s0_0 :
    pcp126_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev42_s0_1 :
    pcp126_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev42_s0_2 :
    pcp126_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev42_s0_3 :
    pcp126_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev42_s0_4 :
    pcp126_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev42_s0_5 :
    pcp126_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp126_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      42 48 1 192 4 86 2 pcp126_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev42_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 42
        86 2 192 4) :=
  pcp126_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp126_ev42_s0_boxes rfl pcp126_ev42_s0_ok

theorem pcp126_ev44_s0_0 :
    pcp126_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp126_ev44_s0_1 :
    pcp126_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp126_ev44_s0_2 :
    pcp126_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp126_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      44 48 1 48 1 45 1 pcp126_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev44_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 44
        45 1 48 1) :=
  pcp126_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp126_ev44_s0_boxes rfl pcp126_ev44_s0_ok

theorem pcp126_ev46_s0_0 :
    pcp126_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp126_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp126_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp126_m11 pcp126_m12 pcp126_m22
      pcp126_m11Col pcp126_m12Col pcp126_m22Col
      pcp126_hsI pcp126_hσI pcp126_heI
      46 48 1 48 1 47 1 pcp126_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp126_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp126_ev46_s0 :
    OnRect 5177 5184 13915 13920 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp126_alpha 48 1 46
        47 1 48 1) :=
  pcp126_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp126_ev46_s0_boxes rfl pcp126_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
