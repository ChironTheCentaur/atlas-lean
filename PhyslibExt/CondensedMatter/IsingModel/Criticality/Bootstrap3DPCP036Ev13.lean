/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP036Core

/-!
# Parent Even Continuum Chunk 13 for `[103/200,517/1000]x[176/125,141/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp036_ev30_s0_0 :
    pcp036_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_1 :
    pcp036_evBoxOk 30
      ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_2 :
    pcp036_evBoxOk 30
      ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_3 :
    pcp036_evBoxOk 30
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_4 :
    pcp036_evBoxOk 30
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_5 :
    pcp036_evBoxOk 30
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_6 :
    pcp036_evBoxOk 30
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_7 :
    pcp036_evBoxOk 30
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_8 :
    pcp036_evBoxOk 30
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_9 :
    pcp036_evBoxOk 30
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_10 :
    pcp036_evBoxOk 30
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_11 :
    pcp036_evBoxOk 30
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_12 :
    pcp036_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_13 :
    pcp036_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_14 :
    pcp036_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_15 :
    pcp036_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_16 :
    pcp036_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev30_s0_17 :
    pcp036_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp036_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 65, 2, 9, 4, 1⟩, ⟨65, 67, 2, 8, 4, 1⟩, ⟨67, 69, 2, 8, 3, 1⟩,
   ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp036_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      30 48 1 192 4 62 2 pcp036_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev30_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev30_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 30
        62 2 192 4) :=
  pcp036_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp036_ev30_s0_boxes rfl pcp036_ev30_s0_ok

theorem pcp036_ev32_s0_0 :
    pcp036_evBoxOk 32
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_1 :
    pcp036_evBoxOk 32
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_2 :
    pcp036_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_3 :
    pcp036_evBoxOk 32
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_4 :
    pcp036_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_5 :
    pcp036_evBoxOk 32
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_6 :
    pcp036_evBoxOk 32
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_7 :
    pcp036_evBoxOk 32
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_8 :
    pcp036_evBoxOk 32
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_9 :
    pcp036_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_10 :
    pcp036_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_11 :
    pcp036_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_12 :
    pcp036_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_13 :
    pcp036_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev32_s0_14 :
    pcp036_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 4, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 4, 0⟩,
   ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 4, 0⟩,
   ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      32 48 1 48 1 33 1 pcp036_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev32_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 32
        33 1 48 1) :=
  pcp036_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp036_ev32_s0_boxes rfl pcp036_ev32_s0_ok

theorem pcp036_ev34_s0_0 :
    pcp036_evBoxOk 34
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_1 :
    pcp036_evBoxOk 34
      ⟨36, 37, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_2 :
    pcp036_evBoxOk 34
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_3 :
    pcp036_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_4 :
    pcp036_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_5 :
    pcp036_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_6 :
    pcp036_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_7 :
    pcp036_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_8 :
    pcp036_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_9 :
    pcp036_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_10 :
    pcp036_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_11 :
    pcp036_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev34_s0_12 :
    pcp036_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev34_s0_boxes : List EvenFastBox :=
  [⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 4, 0⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      34 48 1 48 1 35 1 pcp036_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev34_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 34
        35 1 48 1) :=
  pcp036_evenSeg 34 35 1 (by decide) 48 1 (by decide)
    pcp036_ev34_s0_boxes rfl pcp036_ev34_s0_ok

theorem pcp036_ev36_s0_0 :
    pcp036_evBoxOk 36
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_1 :
    pcp036_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_2 :
    pcp036_evBoxOk 36
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_3 :
    pcp036_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_4 :
    pcp036_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_5 :
    pcp036_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_6 :
    pcp036_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_7 :
    pcp036_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_8 :
    pcp036_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_9 :
    pcp036_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev36_s0_10 :
    pcp036_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev36_s0_boxes : List EvenFastBox :=
  [⟨37, 38, 1, 6, 4, 1⟩, ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      36 48 1 48 1 37 1 pcp036_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev36_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 36
        37 1 48 1) :=
  pcp036_evenSeg 36 37 1 (by decide) 48 1 (by decide)
    pcp036_ev36_s0_boxes rfl pcp036_ev36_s0_ok

theorem pcp036_ev38_s0_0 :
    pcp036_evBoxOk 38
      ⟨39, 40, 1, 5, 5, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_1 :
    pcp036_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_2 :
    pcp036_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_3 :
    pcp036_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_4 :
    pcp036_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_5 :
    pcp036_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_6 :
    pcp036_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_7 :
    pcp036_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev38_s0_8 :
    pcp036_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 5, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      38 48 1 48 1 39 1 pcp036_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev38_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 38
        39 1 48 1) :=
  pcp036_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp036_ev38_s0_boxes rfl pcp036_ev38_s0_ok

theorem pcp036_ev40_s0_0 :
    pcp036_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev40_s0_1 :
    pcp036_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev40_s0_2 :
    pcp036_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev40_s0_3 :
    pcp036_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev40_s0_4 :
    pcp036_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev40_s0_5 :
    pcp036_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev40_s0_6 :
    pcp036_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      40 48 1 48 1 41 1 pcp036_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev40_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 40
        41 1 48 1) :=
  pcp036_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp036_ev40_s0_boxes rfl pcp036_ev40_s0_ok

theorem pcp036_ev42_s0_0 :
    pcp036_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev42_s0_1 :
    pcp036_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev42_s0_2 :
    pcp036_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev42_s0_3 :
    pcp036_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev42_s0_4 :
    pcp036_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      42 48 1 48 1 43 1 pcp036_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev42_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 42
        43 1 48 1) :=
  pcp036_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp036_ev42_s0_boxes rfl pcp036_ev42_s0_ok

theorem pcp036_ev44_s0_0 :
    pcp036_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev44_s0_1 :
    pcp036_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp036_ev44_s0_2 :
    pcp036_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      44 48 1 48 1 45 1 pcp036_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev44_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 44
        45 1 48 1) :=
  pcp036_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp036_ev44_s0_boxes rfl pcp036_ev44_s0_ok

theorem pcp036_ev46_s0_0 :
    pcp036_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp036_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp036_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp036_m11 pcp036_m12 pcp036_m22
      pcp036_m11Col pcp036_m12Col pcp036_m22Col
      pcp036_hsI pcp036_hσI pcp036_heI
      46 48 1 48 1 47 1 pcp036_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp036_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp036_ev46_s0 :
    OnRect 515 517 1408 1410 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 46
        47 1 48 1) :=
  pcp036_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp036_ev46_s0_boxes rfl pcp036_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
