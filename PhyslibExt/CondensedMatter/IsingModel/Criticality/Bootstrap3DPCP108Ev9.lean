/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP108Core

/-!
# Parent Even Continuum Chunk 9 for `[517/1000,324/625]x[1209/1000,243/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp108_ev22_s0_0 :
    pcp108_evBoxOk 22
      ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_1 :
    pcp108_evBoxOk 22
      ⟨47, 49, 2, 13, 4, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_2 :
    pcp108_evBoxOk 22
      ⟨49, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_3 :
    pcp108_evBoxOk 22
      ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_4 :
    pcp108_evBoxOk 22
      ⟨53, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_5 :
    pcp108_evBoxOk 22
      ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_6 :
    pcp108_evBoxOk 22
      ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_7 :
    pcp108_evBoxOk 22
      ⟨59, 61, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_8 :
    pcp108_evBoxOk 22
      ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_9 :
    pcp108_evBoxOk 22
      ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_10 :
    pcp108_evBoxOk 22
      ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_11 :
    pcp108_evBoxOk 22
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_12 :
    pcp108_evBoxOk 22
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_13 :
    pcp108_evBoxOk 22
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_14 :
    pcp108_evBoxOk 22
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_15 :
    pcp108_evBoxOk 22
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_16 :
    pcp108_evBoxOk 22
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_17 :
    pcp108_evBoxOk 22
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_18 :
    pcp108_evBoxOk 22
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_19 :
    pcp108_evBoxOk 22
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_20 :
    pcp108_evBoxOk 22
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_21 :
    pcp108_evBoxOk 22
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_22 :
    pcp108_evBoxOk 22
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_23 :
    pcp108_evBoxOk 22
      ⟨91, 95, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev22_s0_24 :
    pcp108_evBoxOk 22
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp108_ev22_s0_boxes : List EvenFastBox :=
  [⟨46, 47, 2, 13, 3, 1⟩, ⟨47, 49, 2, 13, 4, 1⟩, ⟨49, 51, 2, 12, 4, 1⟩, ⟨51, 53, 2, 12, 4, 1⟩,
   ⟨53, 55, 2, 11, 3, 1⟩, ⟨55, 57, 2, 11, 3, 1⟩, ⟨57, 59, 2, 10, 3, 1⟩, ⟨59, 61, 2, 10, 3, 1⟩,
   ⟨61, 63, 2, 9, 3, 1⟩, ⟨63, 65, 2, 9, 3, 1⟩, ⟨65, 67, 2, 8, 3, 1⟩, ⟨67, 69, 2, 8, 3, 1⟩,
   ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 4, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 95, 2, 2, 2, 1⟩,
   ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp108_ev22_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp108_m11 pcp108_m12 pcp108_m22
      pcp108_m11Col pcp108_m12Col pcp108_m22Col
      pcp108_hsI pcp108_hσI pcp108_heI
      22 48 1 96 2 46 2 pcp108_ev22_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev22_s0_24 <|
  checkEvenSegFast_nil (by decide)

theorem pcp108_ev22_s0 :
    OnRect 2585 2592 6045 6075 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 22
        46 2 96 2) :=
  pcp108_evenSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp108_ev22_s0_boxes rfl pcp108_ev22_s0_ok

theorem pcp108_ev24_s0_0 :
    pcp108_evBoxOk 24
      ⟨25, 26, 1, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_1 :
    pcp108_evBoxOk 24
      ⟨26, 27, 1, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_2 :
    pcp108_evBoxOk 24
      ⟨27, 28, 1, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_3 :
    pcp108_evBoxOk 24
      ⟨28, 29, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_4 :
    pcp108_evBoxOk 24
      ⟨29, 30, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_5 :
    pcp108_evBoxOk 24
      ⟨30, 31, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_6 :
    pcp108_evBoxOk 24
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_7 :
    pcp108_evBoxOk 24
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_8 :
    pcp108_evBoxOk 24
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_9 :
    pcp108_evBoxOk 24
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_10 :
    pcp108_evBoxOk 24
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_11 :
    pcp108_evBoxOk 24
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_12 :
    pcp108_evBoxOk 24
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_13 :
    pcp108_evBoxOk 24
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_14 :
    pcp108_evBoxOk 24
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_15 :
    pcp108_evBoxOk 24
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_16 :
    pcp108_evBoxOk 24
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_17 :
    pcp108_evBoxOk 24
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_18 :
    pcp108_evBoxOk 24
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_19 :
    pcp108_evBoxOk 24
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_20 :
    pcp108_evBoxOk 24
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev24_s0_21 :
    pcp108_evBoxOk 24
      ⟨46, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp108_ev24_s0_boxes : List EvenFastBox :=
  [⟨25, 26, 1, 12, 4, 1⟩, ⟨26, 27, 1, 11, 3, 1⟩, ⟨27, 28, 1, 11, 3, 1⟩, ⟨28, 29, 1, 10, 3, 1⟩,
   ⟨29, 30, 1, 10, 3, 1⟩, ⟨30, 31, 1, 9, 3, 1⟩, ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩,
   ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩,
   ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 48, 1, 1, 1, 1⟩]
theorem pcp108_ev24_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp108_m11 pcp108_m12 pcp108_m22
      pcp108_m11Col pcp108_m12Col pcp108_m22Col
      pcp108_hsI pcp108_hσI pcp108_heI
      24 48 1 48 1 25 1 pcp108_ev24_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev24_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp108_ev24_s0 :
    OnRect 2585 2592 6045 6075 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 24
        25 1 48 1) :=
  pcp108_evenSeg 24 25 1 (by decide) 48 1 (by decide)
    pcp108_ev24_s0_boxes rfl pcp108_ev24_s0_ok

theorem pcp108_ev26_s0_0 :
    pcp108_evBoxOk 26
      ⟨27, 28, 1, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_1 :
    pcp108_evBoxOk 26
      ⟨28, 29, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_2 :
    pcp108_evBoxOk 26
      ⟨29, 30, 1, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_3 :
    pcp108_evBoxOk 26
      ⟨30, 31, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_4 :
    pcp108_evBoxOk 26
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_5 :
    pcp108_evBoxOk 26
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_6 :
    pcp108_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_7 :
    pcp108_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_8 :
    pcp108_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_9 :
    pcp108_evBoxOk 26
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_10 :
    pcp108_evBoxOk 26
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_11 :
    pcp108_evBoxOk 26
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_12 :
    pcp108_evBoxOk 26
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_13 :
    pcp108_evBoxOk 26
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_14 :
    pcp108_evBoxOk 26
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_15 :
    pcp108_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_16 :
    pcp108_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_17 :
    pcp108_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_18 :
    pcp108_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_19 :
    pcp108_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp108_ev26_s0_20 :
    pcp108_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp108_ev26_s0_boxes : List EvenFastBox :=
  [⟨27, 28, 1, 11, 4, 1⟩, ⟨28, 29, 1, 10, 3, 1⟩, ⟨29, 30, 1, 10, 3, 1⟩, ⟨30, 31, 1, 9, 3, 1⟩,
   ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩,
   ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩,
   ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp108_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp108_m11 pcp108_m12 pcp108_m22
      pcp108_m11Col pcp108_m12Col pcp108_m22Col
      pcp108_hsI pcp108_hσI pcp108_heI
      26 48 1 48 1 27 1 pcp108_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp108_ev26_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp108_ev26_s0 :
    OnRect 2585 2592 6045 6075 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 26
        27 1 48 1) :=
  pcp108_evenSeg 26 27 1 (by decide) 48 1 (by decide)
    pcp108_ev26_s0_boxes rfl pcp108_ev26_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
