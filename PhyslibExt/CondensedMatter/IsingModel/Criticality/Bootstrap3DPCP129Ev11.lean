/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP129Core

/-!
# Parent Even Continuum Chunk 11 for `[64/125,2051/4000]x[103/80,1031/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp129_ev24_s0_0 :
    pcp129_evBoxOk 24
      ⟨50, 51, 2, 12, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_1 :
    pcp129_evBoxOk 24
      ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_2 :
    pcp129_evBoxOk 24
      ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_3 :
    pcp129_evBoxOk 24
      ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_4 :
    pcp129_evBoxOk 24
      ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_5 :
    pcp129_evBoxOk 24
      ⟨55, 57, 2, 11, 5, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_6 :
    pcp129_evBoxOk 24
      ⟨57, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_7 :
    pcp129_evBoxOk 24
      ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_8 :
    pcp129_evBoxOk 24
      ⟨61, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_9 :
    pcp129_evBoxOk 24
      ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_10 :
    pcp129_evBoxOk 24
      ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_11 :
    pcp129_evBoxOk 24
      ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_12 :
    pcp129_evBoxOk 24
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_13 :
    pcp129_evBoxOk 24
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_14 :
    pcp129_evBoxOk 24
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_15 :
    pcp129_evBoxOk 24
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_16 :
    pcp129_evBoxOk 24
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_17 :
    pcp129_evBoxOk 24
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_18 :
    pcp129_evBoxOk 24
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_19 :
    pcp129_evBoxOk 24
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_20 :
    pcp129_evBoxOk 24
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_21 :
    pcp129_evBoxOk 24
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_22 :
    pcp129_evBoxOk 24
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_23 :
    pcp129_evBoxOk 24
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_24 :
    pcp129_evBoxOk 24
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev24_s0_25 :
    pcp129_evBoxOk 24
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp129_ev24_s0_boxes : List EvenFastBox :=
  [⟨50, 51, 2, 12, 4, 0⟩, ⟨51, 52, 2, 12, 3, 0⟩, ⟨52, 53, 2, 11, 3, 0⟩, ⟨53, 54, 2, 11, 3, 0⟩,
   ⟨54, 55, 2, 11, 3, 0⟩, ⟨55, 57, 2, 11, 5, 1⟩, ⟨57, 59, 2, 10, 4, 1⟩, ⟨59, 61, 2, 10, 4, 1⟩,
   ⟨61, 63, 2, 9, 4, 1⟩, ⟨63, 65, 2, 9, 4, 1⟩, ⟨65, 67, 2, 8, 4, 1⟩, ⟨67, 69, 2, 8, 4, 1⟩,
   ⟨69, 71, 2, 7, 4, 1⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp129_ev24_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      24 48 1 192 4 50 2 pcp129_ev24_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev24_s0_25 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev24_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 24
        50 2 192 4) :=
  pcp129_evenSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp129_ev24_s0_boxes rfl pcp129_ev24_s0_ok

theorem pcp129_ev26_s0_0 :
    pcp129_evBoxOk 26
      ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_1 :
    pcp129_evBoxOk 26
      ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_2 :
    pcp129_evBoxOk 26
      ⟨28, 29, 1, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_3 :
    pcp129_evBoxOk 26
      ⟨29, 30, 1, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_4 :
    pcp129_evBoxOk 26
      ⟨30, 31, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_5 :
    pcp129_evBoxOk 26
      ⟨31, 32, 1, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_6 :
    pcp129_evBoxOk 26
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_7 :
    pcp129_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_8 :
    pcp129_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_9 :
    pcp129_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_10 :
    pcp129_evBoxOk 26
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_11 :
    pcp129_evBoxOk 26
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_12 :
    pcp129_evBoxOk 26
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_13 :
    pcp129_evBoxOk 26
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_14 :
    pcp129_evBoxOk 26
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_15 :
    pcp129_evBoxOk 26
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_16 :
    pcp129_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_17 :
    pcp129_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_18 :
    pcp129_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_19 :
    pcp129_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_20 :
    pcp129_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev26_s0_21 :
    pcp129_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp129_ev26_s0_boxes : List EvenFastBox :=
  [⟨54, 55, 2, 11, 3, 0⟩, ⟨55, 56, 2, 11, 3, 0⟩, ⟨28, 29, 1, 10, 4, 1⟩, ⟨29, 30, 1, 10, 4, 1⟩,
   ⟨30, 31, 1, 9, 4, 1⟩, ⟨31, 32, 1, 9, 3, 1⟩, ⟨32, 33, 1, 8, 3, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩,
   ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩,
   ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp129_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      26 48 1 48 1 54 2 pcp129_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev26_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev26_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 26
        54 2 48 1) :=
  pcp129_evenSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp129_ev26_s0_boxes rfl pcp129_ev26_s0_ok

theorem pcp129_ev28_s0_0 :
    pcp129_evBoxOk 28
      ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_1 :
    pcp129_evBoxOk 28
      ⟨59, 61, 2, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_2 :
    pcp129_evBoxOk 28
      ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_3 :
    pcp129_evBoxOk 28
      ⟨63, 65, 2, 9, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_4 :
    pcp129_evBoxOk 28
      ⟨65, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_5 :
    pcp129_evBoxOk 28
      ⟨67, 69, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_6 :
    pcp129_evBoxOk 28
      ⟨69, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_7 :
    pcp129_evBoxOk 28
      ⟨71, 73, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_8 :
    pcp129_evBoxOk 28
      ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_9 :
    pcp129_evBoxOk 28
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_10 :
    pcp129_evBoxOk 28
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_11 :
    pcp129_evBoxOk 28
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_12 :
    pcp129_evBoxOk 28
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_13 :
    pcp129_evBoxOk 28
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_14 :
    pcp129_evBoxOk 28
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_15 :
    pcp129_evBoxOk 28
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_16 :
    pcp129_evBoxOk 28
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_17 :
    pcp129_evBoxOk 28
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_18 :
    pcp129_evBoxOk 28
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev28_s0_19 :
    pcp129_evBoxOk 28
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp129_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 3, 0⟩, ⟨59, 61, 2, 10, 4, 1⟩, ⟨61, 63, 2, 9, 3, 1⟩, ⟨63, 65, 2, 9, 4, 0⟩,
   ⟨65, 67, 2, 8, 4, 0⟩, ⟨67, 69, 2, 8, 4, 0⟩, ⟨69, 71, 2, 7, 4, 0⟩, ⟨71, 73, 2, 7, 4, 0⟩,
   ⟨73, 75, 2, 6, 4, 0⟩, ⟨75, 77, 2, 6, 4, 0⟩, ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩,
   ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp129_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      28 48 1 192 4 58 2 pcp129_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev28_s0_19 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev28_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 28
        58 2 192 4) :=
  pcp129_evenSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp129_ev28_s0_boxes rfl pcp129_ev28_s0_ok

theorem pcp129_ev30_s0_0 :
    pcp129_evBoxOk 30
      ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_1 :
    pcp129_evBoxOk 30
      ⟨32, 33, 1, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_2 :
    pcp129_evBoxOk 30
      ⟨33, 34, 1, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_3 :
    pcp129_evBoxOk 30
      ⟨34, 35, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_4 :
    pcp129_evBoxOk 30
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_5 :
    pcp129_evBoxOk 30
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_6 :
    pcp129_evBoxOk 30
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_7 :
    pcp129_evBoxOk 30
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_8 :
    pcp129_evBoxOk 30
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_9 :
    pcp129_evBoxOk 30
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_10 :
    pcp129_evBoxOk 30
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_11 :
    pcp129_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_12 :
    pcp129_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_13 :
    pcp129_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_14 :
    pcp129_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_15 :
    pcp129_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev30_s0_16 :
    pcp129_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp129_ev30_s0_boxes : List EvenFastBox :=
  [⟨31, 32, 1, 9, 4, 1⟩, ⟨32, 33, 1, 8, 4, 0⟩, ⟨33, 34, 1, 8, 4, 0⟩, ⟨34, 35, 1, 7, 3, 0⟩,
   ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp129_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      30 48 1 48 1 31 1 pcp129_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev30_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev30_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 30
        31 1 48 1) :=
  pcp129_evenSeg 30 31 1 (by decide) 48 1 (by decide)
    pcp129_ev30_s0_boxes rfl pcp129_ev30_s0_ok

theorem pcp129_ev32_s0_0 :
    pcp129_evBoxOk 32
      ⟨33, 34, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_1 :
    pcp129_evBoxOk 32
      ⟨34, 35, 1, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_2 :
    pcp129_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_3 :
    pcp129_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_4 :
    pcp129_evBoxOk 32
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_5 :
    pcp129_evBoxOk 32
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_6 :
    pcp129_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_7 :
    pcp129_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_8 :
    pcp129_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_9 :
    pcp129_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_10 :
    pcp129_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_11 :
    pcp129_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_12 :
    pcp129_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_13 :
    pcp129_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev32_s0_14 :
    pcp129_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp129_ev32_s0_boxes : List EvenFastBox :=
  [⟨33, 34, 1, 8, 4, 1⟩, ⟨34, 35, 1, 7, 4, 0⟩, ⟨35, 36, 1, 7, 3, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp129_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      32 48 1 48 1 33 1 pcp129_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev32_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev32_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 32
        33 1 48 1) :=
  pcp129_evenSeg 32 33 1 (by decide) 48 1 (by decide)
    pcp129_ev32_s0_boxes rfl pcp129_ev32_s0_ok

theorem pcp129_ev34_s0_0 :
    pcp129_evBoxOk 34
      ⟨35, 36, 1, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_1 :
    pcp129_evBoxOk 34
      ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_2 :
    pcp129_evBoxOk 34
      ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_3 :
    pcp129_evBoxOk 34
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_4 :
    pcp129_evBoxOk 34
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_5 :
    pcp129_evBoxOk 34
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_6 :
    pcp129_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_7 :
    pcp129_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_8 :
    pcp129_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_9 :
    pcp129_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_10 :
    pcp129_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_11 :
    pcp129_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev34_s0_12 :
    pcp129_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp129_ev34_s0_boxes : List EvenFastBox :=
  [⟨35, 36, 1, 7, 4, 0⟩, ⟨36, 37, 1, 6, 3, 0⟩, ⟨37, 38, 1, 6, 3, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp129_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      34 48 1 48 1 35 1 pcp129_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev34_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 34
        35 1 48 1) :=
  pcp129_evenSeg 34 35 1 (by decide) 48 1 (by decide)
    pcp129_ev34_s0_boxes rfl pcp129_ev34_s0_ok

theorem pcp129_ev36_s0_0 :
    pcp129_evBoxOk 36
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_1 :
    pcp129_evBoxOk 36
      ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_2 :
    pcp129_evBoxOk 36
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_3 :
    pcp129_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_4 :
    pcp129_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_5 :
    pcp129_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_6 :
    pcp129_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_7 :
    pcp129_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_8 :
    pcp129_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_9 :
    pcp129_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp129_ev36_s0_10 :
    pcp129_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp129_ev36_s0_boxes : List EvenFastBox :=
  [⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 3, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp129_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp129_m11 pcp129_m12 pcp129_m22
      pcp129_m11Col pcp129_m12Col pcp129_m22Col
      pcp129_hsI pcp129_hσI pcp129_heI
      36 48 1 48 1 37 1 pcp129_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp129_ev36_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp129_ev36_s0 :
    OnRect 2048 2051 5150 5155 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 36
        37 1 48 1) :=
  pcp129_evenSeg 36 37 1 (by decide) 48 1 (by decide)
    pcp129_ev36_s0_boxes rfl pcp129_ev36_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
