/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP130Core

/-!
# Parent Even Continuum Chunk 8 for `[64/125,4099/8000]x[2063/1600,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp130_ev26_s0_0 :
    pcp130_evBoxOk 26
      ⟨27, 28, 1, 11, 5, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_1 :
    pcp130_evBoxOk 26
      ⟨28, 29, 1, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_2 :
    pcp130_evBoxOk 26
      ⟨29, 30, 1, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_3 :
    pcp130_evBoxOk 26
      ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_4 :
    pcp130_evBoxOk 26
      ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_5 :
    pcp130_evBoxOk 26
      ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_6 :
    pcp130_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_7 :
    pcp130_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_8 :
    pcp130_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_9 :
    pcp130_evBoxOk 26
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_10 :
    pcp130_evBoxOk 26
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_11 :
    pcp130_evBoxOk 26
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_12 :
    pcp130_evBoxOk 26
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_13 :
    pcp130_evBoxOk 26
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_14 :
    pcp130_evBoxOk 26
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_15 :
    pcp130_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_16 :
    pcp130_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_17 :
    pcp130_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_18 :
    pcp130_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_19 :
    pcp130_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev26_s0_20 :
    pcp130_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev26_s0_boxes : List EvenFastBox :=
  [⟨27, 28, 1, 11, 5, 0⟩, ⟨28, 29, 1, 10, 4, 0⟩, ⟨29, 30, 1, 10, 3, 0⟩, ⟨30, 31, 1, 9, 3, 0⟩,
   ⟨31, 32, 1, 9, 3, 0⟩, ⟨32, 33, 1, 8, 3, 0⟩, ⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      26 48 1 48 1 27 1 pcp130_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev26_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev26_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 26
        27 1 48 1) :=
  pcp130_evenSeg 26 27 1 (by decide) 48 1 (by decide)
    pcp130_ev26_s0_boxes rfl pcp130_ev26_s0_ok

theorem pcp130_ev28_s0_0 :
    pcp130_evBoxOk 28
      ⟨29, 30, 1, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_1 :
    pcp130_evBoxOk 28
      ⟨30, 31, 1, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_2 :
    pcp130_evBoxOk 28
      ⟨31, 32, 1, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_3 :
    pcp130_evBoxOk 28
      ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_4 :
    pcp130_evBoxOk 28
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_5 :
    pcp130_evBoxOk 28
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_6 :
    pcp130_evBoxOk 28
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_7 :
    pcp130_evBoxOk 28
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_8 :
    pcp130_evBoxOk 28
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_9 :
    pcp130_evBoxOk 28
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_10 :
    pcp130_evBoxOk 28
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_11 :
    pcp130_evBoxOk 28
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_12 :
    pcp130_evBoxOk 28
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_13 :
    pcp130_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_14 :
    pcp130_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_15 :
    pcp130_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_16 :
    pcp130_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_17 :
    pcp130_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev28_s0_18 :
    pcp130_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev28_s0_boxes : List EvenFastBox :=
  [⟨29, 30, 1, 10, 4, 0⟩, ⟨30, 31, 1, 9, 3, 0⟩, ⟨31, 32, 1, 9, 3, 0⟩, ⟨32, 33, 1, 8, 3, 0⟩,
   ⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩, ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      28 48 1 48 1 29 1 pcp130_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev28_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev28_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 28
        29 1 48 1) :=
  pcp130_evenSeg 28 29 1 (by decide) 48 1 (by decide)
    pcp130_ev28_s0_boxes rfl pcp130_ev28_s0_ok

theorem pcp130_ev30_s0_0 :
    pcp130_evBoxOk 30
      ⟨31, 32, 1, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_1 :
    pcp130_evBoxOk 30
      ⟨32, 33, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_2 :
    pcp130_evBoxOk 30
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_3 :
    pcp130_evBoxOk 30
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_4 :
    pcp130_evBoxOk 30
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_5 :
    pcp130_evBoxOk 30
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_6 :
    pcp130_evBoxOk 30
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_7 :
    pcp130_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_8 :
    pcp130_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_9 :
    pcp130_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_10 :
    pcp130_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_11 :
    pcp130_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_12 :
    pcp130_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_13 :
    pcp130_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_14 :
    pcp130_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_15 :
    pcp130_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev30_s0_16 :
    pcp130_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev30_s0_boxes : List EvenFastBox :=
  [⟨31, 32, 1, 9, 4, 0⟩, ⟨32, 33, 1, 8, 3, 0⟩, ⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      30 48 1 48 1 31 1 pcp130_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev30_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev30_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 30
        31 1 48 1) :=
  pcp130_evenSeg 30 31 1 (by decide) 48 1 (by decide)
    pcp130_ev30_s0_boxes rfl pcp130_ev30_s0_ok

theorem pcp130_ev32_s0_0 :
    pcp130_evBoxOk 32
      ⟨33, 34, 1, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_1 :
    pcp130_evBoxOk 32
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_2 :
    pcp130_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_3 :
    pcp130_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_4 :
    pcp130_evBoxOk 32
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_5 :
    pcp130_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_6 :
    pcp130_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_7 :
    pcp130_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_8 :
    pcp130_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_9 :
    pcp130_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_10 :
    pcp130_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_11 :
    pcp130_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_12 :
    pcp130_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_13 :
    pcp130_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev32_s0_14 :
    pcp130_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 3, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩, ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      32 48 1 48 1 33 1 pcp130_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev32_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 32
        33 1 48 1) :=
  pcp130_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp130_ev32_s0_boxes rfl pcp130_ev32_s0_ok

theorem pcp130_ev34_s0_0 :
    pcp130_evBoxOk 34
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_1 :
    pcp130_evBoxOk 34
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_2 :
    pcp130_evBoxOk 34
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_3 :
    pcp130_evBoxOk 34
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_4 :
    pcp130_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_5 :
    pcp130_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_6 :
    pcp130_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_7 :
    pcp130_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_8 :
    pcp130_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_9 :
    pcp130_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_10 :
    pcp130_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_11 :
    pcp130_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev34_s0_12 :
    pcp130_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev34_s0_boxes : List EvenFastBox :=
  [⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      34 48 1 48 1 35 1 pcp130_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev34_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 34
        35 1 48 1) :=
  pcp130_evenSeg 34 35 1 (by decide) 48 1 (by decide)
    pcp130_ev34_s0_boxes rfl pcp130_ev34_s0_ok

theorem pcp130_ev36_s0_0 :
    pcp130_evBoxOk 36
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_1 :
    pcp130_evBoxOk 36
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_2 :
    pcp130_evBoxOk 36
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_3 :
    pcp130_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_4 :
    pcp130_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_5 :
    pcp130_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_6 :
    pcp130_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_7 :
    pcp130_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_8 :
    pcp130_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_9 :
    pcp130_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev36_s0_10 :
    pcp130_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev36_s0_boxes : List EvenFastBox :=
  [⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      36 48 1 48 1 37 1 pcp130_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev36_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 36
        37 1 48 1) :=
  pcp130_evenSeg 36 37 1 (by decide) 48 1 (by decide)
    pcp130_ev36_s0_boxes rfl pcp130_ev36_s0_ok

theorem pcp130_ev38_s0_0 :
    pcp130_evBoxOk 38
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_1 :
    pcp130_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_2 :
    pcp130_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_3 :
    pcp130_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_4 :
    pcp130_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_5 :
    pcp130_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_6 :
    pcp130_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev38_s0_7 :
    pcp130_evBoxOk 38
      ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp130_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 48, 1, 1, 1, 1⟩]
theorem pcp130_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      38 48 1 48 1 39 1 pcp130_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev38_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev38_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 38
        39 1 48 1) :=
  pcp130_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp130_ev38_s0_boxes rfl pcp130_ev38_s0_ok

theorem pcp130_ev40_s0_0 :
    pcp130_evBoxOk 40
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev40_s0_1 :
    pcp130_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev40_s0_2 :
    pcp130_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev40_s0_3 :
    pcp130_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev40_s0_4 :
    pcp130_evBoxOk 40
      ⟨45, 47, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp130_ev40_s0_5 :
    pcp130_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 47, 1, 2, 2, 1⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      40 48 1 48 1 41 1 pcp130_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev40_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev40_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 40
        41 1 48 1) :=
  pcp130_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp130_ev40_s0_boxes rfl pcp130_ev40_s0_ok

theorem pcp130_ev42_s0_0 :
    pcp130_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev42_s0_1 :
    pcp130_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev42_s0_2 :
    pcp130_evBoxOk 42
      ⟨45, 47, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp130_ev42_s0_3 :
    pcp130_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 47, 1, 2, 2, 1⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      42 48 1 48 1 43 1 pcp130_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev42_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev42_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 42
        43 1 48 1) :=
  pcp130_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp130_ev42_s0_boxes rfl pcp130_ev42_s0_ok

theorem pcp130_ev44_s0_0 :
    pcp130_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp130_ev44_s0_1 :
    pcp130_evBoxOk 44
      ⟨46, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      44 48 1 48 1 45 1 pcp130_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev44_s0_1 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev44_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 44
        45 1 48 1) :=
  pcp130_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp130_ev44_s0_boxes rfl pcp130_ev44_s0_ok

theorem pcp130_ev46_s0_0 :
    pcp130_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp130_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp130_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp130_m11 pcp130_m12 pcp130_m22
      pcp130_m11Col pcp130_m12Col pcp130_m22Col
      pcp130_hsI pcp130_hσI pcp130_heI
      46 48 1 48 1 47 1 pcp130_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp130_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp130_ev46_s0 :
    OnRect 4096 4099 10315 10320 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 46
        47 1 48 1) :=
  pcp130_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp130_ev46_s0_boxes rfl pcp130_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
