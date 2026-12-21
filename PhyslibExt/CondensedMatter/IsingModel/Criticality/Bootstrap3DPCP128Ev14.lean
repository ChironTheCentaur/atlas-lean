/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP128Core

/-!
# Parent Even Continuum Chunk 14 for `[509/1000,1021/2000]x[101/80,253/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp128_ev30_s0_0 :
    pcp128_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_1 :
    pcp128_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_2 :
    pcp128_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_3 :
    pcp128_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_4 :
    pcp128_evBoxOk 30
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_5 :
    pcp128_evBoxOk 30
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_6 :
    pcp128_evBoxOk 30
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_7 :
    pcp128_evBoxOk 30
      ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_8 :
    pcp128_evBoxOk 30
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_9 :
    pcp128_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_10 :
    pcp128_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_11 :
    pcp128_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_12 :
    pcp128_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_13 :
    pcp128_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_14 :
    pcp128_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_15 :
    pcp128_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_16 :
    pcp128_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_17 :
    pcp128_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_18 :
    pcp128_evBoxOk 30
      ⟨94, 95, 2, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev30_s0_19 :
    pcp128_evBoxOk 30
      ⟨95, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp128_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨33, 34, 1, 8, 4, 1⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 4, 1⟩, ⟨36, 37, 1, 6, 4, 1⟩,
   ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨94, 95, 2, 1, 1, 1⟩, ⟨95, 96, 2, 1, 1, 1⟩]
theorem pcp128_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      30 48 1 96 2 62 2 pcp128_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev30_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev30_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 30
        62 2 96 2) :=
  pcp128_evenSeg 30 62 2 (by decide) 96 2 (by decide)
    pcp128_ev30_s0_boxes rfl pcp128_ev30_s0_ok

theorem pcp128_ev32_s0_0 :
    pcp128_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_1 :
    pcp128_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_2 :
    pcp128_evBoxOk 32
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_3 :
    pcp128_evBoxOk 32
      ⟨35, 36, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_4 :
    pcp128_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_5 :
    pcp128_evBoxOk 32
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_6 :
    pcp128_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_7 :
    pcp128_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_8 :
    pcp128_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_9 :
    pcp128_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_10 :
    pcp128_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_11 :
    pcp128_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_12 :
    pcp128_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_13 :
    pcp128_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_14 :
    pcp128_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev32_s0_15 :
    pcp128_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp128_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 4, 1⟩,
   ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩,
   ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp128_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      32 48 1 48 1 66 2 pcp128_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev32_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev32_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 32
        66 2 48 1) :=
  pcp128_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp128_ev32_s0_boxes rfl pcp128_ev32_s0_ok

theorem pcp128_ev34_s0_0 :
    pcp128_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_1 :
    pcp128_evBoxOk 34
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_2 :
    pcp128_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_3 :
    pcp128_evBoxOk 34
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_4 :
    pcp128_evBoxOk 34
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_5 :
    pcp128_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_6 :
    pcp128_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_7 :
    pcp128_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_8 :
    pcp128_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_9 :
    pcp128_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_10 :
    pcp128_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_11 :
    pcp128_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_12 :
    pcp128_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev34_s0_13 :
    pcp128_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp128_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp128_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      34 48 1 192 4 70 2 pcp128_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev34_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev34_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 34
        70 2 192 4) :=
  pcp128_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp128_ev34_s0_boxes rfl pcp128_ev34_s0_ok

theorem pcp128_ev36_s0_0 :
    pcp128_evBoxOk 36
      ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_1 :
    pcp128_evBoxOk 36
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_2 :
    pcp128_evBoxOk 36
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_3 :
    pcp128_evBoxOk 36
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_4 :
    pcp128_evBoxOk 36
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_5 :
    pcp128_evBoxOk 36
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_6 :
    pcp128_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_7 :
    pcp128_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_8 :
    pcp128_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_9 :
    pcp128_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_10 :
    pcp128_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev36_s0_11 :
    pcp128_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp128_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩,
   ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp128_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      36 48 1 192 4 74 2 pcp128_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev36_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 36
        74 2 192 4) :=
  pcp128_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp128_ev36_s0_boxes rfl pcp128_ev36_s0_ok

theorem pcp128_ev38_s0_0 :
    pcp128_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_1 :
    pcp128_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_2 :
    pcp128_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_3 :
    pcp128_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_4 :
    pcp128_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_5 :
    pcp128_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_6 :
    pcp128_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_7 :
    pcp128_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev38_s0_8 :
    pcp128_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp128_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp128_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      38 48 1 48 1 39 1 pcp128_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev38_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 38
        39 1 48 1) :=
  pcp128_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp128_ev38_s0_boxes rfl pcp128_ev38_s0_ok

theorem pcp128_ev40_s0_0 :
    pcp128_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev40_s0_1 :
    pcp128_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev40_s0_2 :
    pcp128_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev40_s0_3 :
    pcp128_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev40_s0_4 :
    pcp128_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev40_s0_5 :
    pcp128_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev40_s0_6 :
    pcp128_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp128_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp128_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      40 48 1 48 1 41 1 pcp128_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev40_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 40
        41 1 48 1) :=
  pcp128_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp128_ev40_s0_boxes rfl pcp128_ev40_s0_ok

theorem pcp128_ev42_s0_0 :
    pcp128_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev42_s0_1 :
    pcp128_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev42_s0_2 :
    pcp128_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev42_s0_3 :
    pcp128_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev42_s0_4 :
    pcp128_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp128_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp128_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      42 48 1 48 1 43 1 pcp128_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev42_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 42
        43 1 48 1) :=
  pcp128_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp128_ev42_s0_boxes rfl pcp128_ev42_s0_ok

theorem pcp128_ev44_s0_0 :
    pcp128_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp128_ev44_s0_1 :
    pcp128_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp128_ev44_s0_2 :
    pcp128_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp128_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp128_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      44 48 1 48 1 45 1 pcp128_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev44_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 44
        45 1 48 1) :=
  pcp128_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp128_ev44_s0_boxes rfl pcp128_ev44_s0_ok

theorem pcp128_ev46_s0_0 :
    pcp128_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp128_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp128_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp128_m11 pcp128_m12 pcp128_m22
      pcp128_m11Col pcp128_m12Col pcp128_m22Col
      pcp128_hsI pcp128_hσI pcp128_heI
      46 48 1 48 1 47 1 pcp128_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp128_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp128_ev46_s0 :
    OnRect 1018 1021 2525 2530 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp128_alpha 48 1 46
        47 1 48 1) :=
  pcp128_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp128_ev46_s0_boxes rfl pcp128_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
