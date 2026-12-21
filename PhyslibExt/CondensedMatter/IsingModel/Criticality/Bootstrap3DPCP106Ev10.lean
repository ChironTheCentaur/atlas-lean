/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP106Core

/-!
# Parent Even Continuum Chunk 10 for `[103/200,1031/2000]x[2793/2000,1397/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp106_ev30_s0_0 :
    pcp106_evBoxOk 30
      ⟨62, 63, 2, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_1 :
    pcp106_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_2 :
    pcp106_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_3 :
    pcp106_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_4 :
    pcp106_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_5 :
    pcp106_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_6 :
    pcp106_evBoxOk 30
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_7 :
    pcp106_evBoxOk 30
      ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_8 :
    pcp106_evBoxOk 30
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_9 :
    pcp106_evBoxOk 30
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_10 :
    pcp106_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_11 :
    pcp106_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_12 :
    pcp106_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_13 :
    pcp106_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_14 :
    pcp106_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_15 :
    pcp106_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_16 :
    pcp106_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_17 :
    pcp106_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_18 :
    pcp106_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev30_s0_19 :
    pcp106_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 4, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨64, 65, 2, 8, 3, 0⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 4, 0⟩,
   ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩,
   ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      30 48 1 48 1 62 2 pcp106_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev30_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev30_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 30
        62 2 48 1) :=
  pcp106_evenSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp106_ev30_s0_boxes rfl pcp106_ev30_s0_ok

theorem pcp106_ev32_s0_0 :
    pcp106_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_1 :
    pcp106_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_2 :
    pcp106_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_3 :
    pcp106_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_4 :
    pcp106_evBoxOk 32
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_5 :
    pcp106_evBoxOk 32
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_6 :
    pcp106_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_7 :
    pcp106_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_8 :
    pcp106_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_9 :
    pcp106_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_10 :
    pcp106_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_11 :
    pcp106_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_12 :
    pcp106_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_13 :
    pcp106_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_14 :
    pcp106_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_15 :
    pcp106_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev32_s0_16 :
    pcp106_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      32 48 1 48 1 66 2 pcp106_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev32_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev32_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 32
        66 2 48 1) :=
  pcp106_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp106_ev32_s0_boxes rfl pcp106_ev32_s0_ok

theorem pcp106_ev34_s0_0 :
    pcp106_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_1 :
    pcp106_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_2 :
    pcp106_evBoxOk 34
      ⟨36, 37, 1, 6, 5, 1⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_3 :
    pcp106_evBoxOk 34
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_4 :
    pcp106_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_5 :
    pcp106_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_6 :
    pcp106_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_7 :
    pcp106_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_8 :
    pcp106_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_9 :
    pcp106_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_10 :
    pcp106_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_11 :
    pcp106_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_12 :
    pcp106_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev34_s0_13 :
    pcp106_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨36, 37, 1, 6, 5, 1⟩, ⟨37, 38, 1, 6, 4, 0⟩,
   ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      34 48 1 48 1 70 2 pcp106_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev34_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 34
        70 2 48 1) :=
  pcp106_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp106_ev34_s0_boxes rfl pcp106_ev34_s0_ok

theorem pcp106_ev36_s0_0 :
    pcp106_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_1 :
    pcp106_evBoxOk 36
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_2 :
    pcp106_evBoxOk 36
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_3 :
    pcp106_evBoxOk 36
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_4 :
    pcp106_evBoxOk 36
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_5 :
    pcp106_evBoxOk 36
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_6 :
    pcp106_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_7 :
    pcp106_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_8 :
    pcp106_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_9 :
    pcp106_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev36_s0_10 :
    pcp106_evBoxOk 36
      ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩,
   ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨93, 96, 2, 1, 1, 0⟩]
theorem pcp106_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      36 48 1 96 2 74 2 pcp106_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev36_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 36
        74 2 96 2) :=
  pcp106_evenSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp106_ev36_s0_boxes rfl pcp106_ev36_s0_ok

theorem pcp106_ev38_s0_0 :
    pcp106_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_1 :
    pcp106_evBoxOk 38
      ⟨79, 81, 2, 5, 5, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_2 :
    pcp106_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_3 :
    pcp106_evBoxOk 38
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_4 :
    pcp106_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_5 :
    pcp106_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_6 :
    pcp106_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_7 :
    pcp106_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev38_s0_8 :
    pcp106_evBoxOk 38
      ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 5, 0⟩, ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨93, 96, 2, 1, 1, 0⟩]
theorem pcp106_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      38 48 1 96 2 78 2 pcp106_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev38_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 38
        78 2 96 2) :=
  pcp106_evenSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp106_ev38_s0_boxes rfl pcp106_ev38_s0_ok

theorem pcp106_ev40_s0_0 :
    pcp106_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp106_ev40_s0_1 :
    pcp106_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev40_s0_2 :
    pcp106_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev40_s0_3 :
    pcp106_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev40_s0_4 :
    pcp106_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev40_s0_5 :
    pcp106_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev40_s0_6 :
    pcp106_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      40 48 1 48 1 41 1 pcp106_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev40_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 40
        41 1 48 1) :=
  pcp106_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp106_ev40_s0_boxes rfl pcp106_ev40_s0_ok

theorem pcp106_ev42_s0_0 :
    pcp106_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev42_s0_1 :
    pcp106_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev42_s0_2 :
    pcp106_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev42_s0_3 :
    pcp106_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev42_s0_4 :
    pcp106_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      42 48 1 48 1 43 1 pcp106_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev42_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 42
        43 1 48 1) :=
  pcp106_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp106_ev42_s0_boxes rfl pcp106_ev42_s0_ok

theorem pcp106_ev44_s0_0 :
    pcp106_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev44_s0_1 :
    pcp106_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp106_ev44_s0_2 :
    pcp106_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      44 48 1 48 1 45 1 pcp106_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev44_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 44
        45 1 48 1) :=
  pcp106_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp106_ev44_s0_boxes rfl pcp106_ev44_s0_ok

theorem pcp106_ev46_s0_0 :
    pcp106_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp106_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp106_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp106_m11 pcp106_m12 pcp106_m22
      pcp106_m11Col pcp106_m12Col pcp106_m22Col
      pcp106_hsI pcp106_hσI pcp106_heI
      46 48 1 48 1 47 1 pcp106_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp106_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp106_ev46_s0 :
    OnRect 1030 1031 2793 2794 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 46
        47 1 48 1) :=
  pcp106_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp106_ev46_s0_boxes rfl pcp106_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
