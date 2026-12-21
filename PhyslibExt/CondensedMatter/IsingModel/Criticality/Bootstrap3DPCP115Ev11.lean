/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP115Core

/-!
# Parent Even Continuum Chunk 11 for `[4141/8000,2071/4000]x[2799/2000,13999/10000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp115_ev30_s0_0 :
    pcp115_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_1 :
    pcp115_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_2 :
    pcp115_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_3 :
    pcp115_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_4 :
    pcp115_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_5 :
    pcp115_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_6 :
    pcp115_evBoxOk 30
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_7 :
    pcp115_evBoxOk 30
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_8 :
    pcp115_evBoxOk 30
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_9 :
    pcp115_evBoxOk 30
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_10 :
    pcp115_evBoxOk 30
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_11 :
    pcp115_evBoxOk 30
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_12 :
    pcp115_evBoxOk 30
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_13 :
    pcp115_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_14 :
    pcp115_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_15 :
    pcp115_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_16 :
    pcp115_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_17 :
    pcp115_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_18 :
    pcp115_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_19 :
    pcp115_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev30_s0_20 :
    pcp115_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨64, 65, 2, 8, 3, 0⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩,
   ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp115_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      30 48 1 48 1 62 2 pcp115_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev30_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev30_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 30
        62 2 48 1) :=
  pcp115_evenSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp115_ev30_s0_boxes rfl pcp115_ev30_s0_ok

theorem pcp115_ev32_s0_0 :
    pcp115_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_1 :
    pcp115_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_2 :
    pcp115_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_3 :
    pcp115_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_4 :
    pcp115_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_5 :
    pcp115_evBoxOk 32
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_6 :
    pcp115_evBoxOk 32
      ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_7 :
    pcp115_evBoxOk 32
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_8 :
    pcp115_evBoxOk 32
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_9 :
    pcp115_evBoxOk 32
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_10 :
    pcp115_evBoxOk 32
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_11 :
    pcp115_evBoxOk 32
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_12 :
    pcp115_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_13 :
    pcp115_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_14 :
    pcp115_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_15 :
    pcp115_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_16 :
    pcp115_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev32_s0_17 :
    pcp115_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 4, 0⟩,
   ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp115_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      32 48 1 192 4 66 2 pcp115_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev32_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev32_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 32
        66 2 192 4) :=
  pcp115_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp115_ev32_s0_boxes rfl pcp115_ev32_s0_ok

theorem pcp115_ev34_s0_0 :
    pcp115_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_1 :
    pcp115_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_2 :
    pcp115_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_3 :
    pcp115_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_4 :
    pcp115_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_5 :
    pcp115_evBoxOk 34
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_6 :
    pcp115_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_7 :
    pcp115_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_8 :
    pcp115_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_9 :
    pcp115_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_10 :
    pcp115_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_11 :
    pcp115_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_12 :
    pcp115_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_13 :
    pcp115_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev34_s0_14 :
    pcp115_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 75, 2, 6, 4, 1⟩,
   ⟨75, 77, 2, 6, 4, 0⟩, ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩,
   ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩,
   ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp115_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      34 48 1 192 4 70 2 pcp115_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev34_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev34_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 34
        70 2 192 4) :=
  pcp115_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp115_ev34_s0_boxes rfl pcp115_ev34_s0_ok

theorem pcp115_ev36_s0_0 :
    pcp115_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_1 :
    pcp115_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_2 :
    pcp115_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_3 :
    pcp115_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_4 :
    pcp115_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_5 :
    pcp115_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_6 :
    pcp115_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_7 :
    pcp115_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_8 :
    pcp115_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_9 :
    pcp115_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_10 :
    pcp115_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev36_s0_11 :
    pcp115_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 0⟩,
   ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp115_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      36 48 1 48 1 74 2 pcp115_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev36_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 36
        74 2 48 1) :=
  pcp115_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp115_ev36_s0_boxes rfl pcp115_ev36_s0_ok

theorem pcp115_ev38_s0_0 :
    pcp115_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_1 :
    pcp115_evBoxOk 38
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_2 :
    pcp115_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_3 :
    pcp115_evBoxOk 38
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_4 :
    pcp115_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_5 :
    pcp115_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_6 :
    pcp115_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_7 :
    pcp115_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_8 :
    pcp115_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev38_s0_9 :
    pcp115_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp115_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      38 48 1 192 4 78 2 pcp115_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev38_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 38
        78 2 192 4) :=
  pcp115_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp115_ev38_s0_boxes rfl pcp115_ev38_s0_ok

theorem pcp115_ev40_s0_0 :
    pcp115_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp115_ev40_s0_1 :
    pcp115_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev40_s0_2 :
    pcp115_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev40_s0_3 :
    pcp115_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev40_s0_4 :
    pcp115_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev40_s0_5 :
    pcp115_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev40_s0_6 :
    pcp115_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp115_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      40 48 1 48 1 41 1 pcp115_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev40_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 40
        41 1 48 1) :=
  pcp115_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp115_ev40_s0_boxes rfl pcp115_ev40_s0_ok

theorem pcp115_ev42_s0_0 :
    pcp115_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev42_s0_1 :
    pcp115_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev42_s0_2 :
    pcp115_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev42_s0_3 :
    pcp115_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev42_s0_4 :
    pcp115_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp115_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      42 48 1 48 1 43 1 pcp115_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev42_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 42
        43 1 48 1) :=
  pcp115_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp115_ev42_s0_boxes rfl pcp115_ev42_s0_ok

theorem pcp115_ev44_s0_0 :
    pcp115_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev44_s0_1 :
    pcp115_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp115_ev44_s0_2 :
    pcp115_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp115_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      44 48 1 48 1 45 1 pcp115_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev44_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 44
        45 1 48 1) :=
  pcp115_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp115_ev44_s0_boxes rfl pcp115_ev44_s0_ok

theorem pcp115_ev46_s0_0 :
    pcp115_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp115_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp115_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp115_m11 pcp115_m12 pcp115_m22
      pcp115_m11Col pcp115_m12Col pcp115_m22Col
      pcp115_hsI pcp115_hσI pcp115_heI
      46 48 1 48 1 47 1 pcp115_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp115_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp115_ev46_s0 :
    OnRect 20705 20710 55980 55996 40000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 46
        47 1 48 1) :=
  pcp115_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp115_ev46_s0_boxes rfl pcp115_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
