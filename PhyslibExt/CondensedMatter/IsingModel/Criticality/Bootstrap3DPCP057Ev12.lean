/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP057Core

/-!
# Parent Even Continuum Chunk 12 for `[103/200,517/1000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp057_ev26_s0_0 :
    pcp057_evBoxOk 26
      ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_1 :
    pcp057_evBoxOk 26
      ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_2 :
    pcp057_evBoxOk 26
      ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_3 :
    pcp057_evBoxOk 26
      ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_4 :
    pcp057_evBoxOk 26
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_5 :
    pcp057_evBoxOk 26
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_6 :
    pcp057_evBoxOk 26
      ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_7 :
    pcp057_evBoxOk 26
      ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_8 :
    pcp057_evBoxOk 26
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_9 :
    pcp057_evBoxOk 26
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_10 :
    pcp057_evBoxOk 26
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_11 :
    pcp057_evBoxOk 26
      ⟨65, 67, 2, 8, 5, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_12 :
    pcp057_evBoxOk 26
      ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_13 :
    pcp057_evBoxOk 26
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_14 :
    pcp057_evBoxOk 26
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_15 :
    pcp057_evBoxOk 26
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_16 :
    pcp057_evBoxOk 26
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_17 :
    pcp057_evBoxOk 26
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_18 :
    pcp057_evBoxOk 26
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_19 :
    pcp057_evBoxOk 26
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_20 :
    pcp057_evBoxOk 26
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_21 :
    pcp057_evBoxOk 26
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_22 :
    pcp057_evBoxOk 26
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_23 :
    pcp057_evBoxOk 26
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_24 :
    pcp057_evBoxOk 26
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_25 :
    pcp057_evBoxOk 26
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev26_s0_26 :
    pcp057_evBoxOk 26
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp057_ev26_s0_boxes : List EvenFastBox :=
  [⟨54, 55, 2, 11, 3, 1⟩, ⟨55, 56, 2, 11, 3, 1⟩, ⟨56, 57, 2, 10, 3, 1⟩, ⟨57, 58, 2, 10, 3, 1⟩,
   ⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨60, 61, 2, 9, 3, 1⟩, ⟨61, 62, 2, 9, 3, 1⟩,
   ⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 67, 2, 8, 5, 1⟩,
   ⟨67, 69, 2, 8, 4, 1⟩, ⟨69, 71, 2, 7, 4, 1⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩,
   ⟨75, 77, 2, 6, 3, 1⟩, ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩,
   ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩,
   ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp057_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp057_m11 pcp057_m12 pcp057_m22
      pcp057_m11Col pcp057_m12Col pcp057_m22Col
      pcp057_hsI pcp057_hσI pcp057_heI
      26 48 1 192 4 54 2 pcp057_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev26_s0_26 <|
  checkEvenSegFast_nil (by decide)

theorem pcp057_ev26_s0 :
    OnRect 515 517 1240 1250 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 26
        54 2 192 4) :=
  pcp057_evenSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp057_ev26_s0_boxes rfl pcp057_ev26_s0_ok

theorem pcp057_ev28_s0_0 :
    pcp057_evBoxOk 28
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_1 :
    pcp057_evBoxOk 28
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_2 :
    pcp057_evBoxOk 28
      ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_3 :
    pcp057_evBoxOk 28
      ⟨61, 63, 2, 9, 5, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_4 :
    pcp057_evBoxOk 28
      ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_5 :
    pcp057_evBoxOk 28
      ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_6 :
    pcp057_evBoxOk 28
      ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_7 :
    pcp057_evBoxOk 28
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_8 :
    pcp057_evBoxOk 28
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_9 :
    pcp057_evBoxOk 28
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_10 :
    pcp057_evBoxOk 28
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_11 :
    pcp057_evBoxOk 28
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_12 :
    pcp057_evBoxOk 28
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_13 :
    pcp057_evBoxOk 28
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_14 :
    pcp057_evBoxOk 28
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_15 :
    pcp057_evBoxOk 28
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_16 :
    pcp057_evBoxOk 28
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_17 :
    pcp057_evBoxOk 28
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_18 :
    pcp057_evBoxOk 28
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_19 :
    pcp057_evBoxOk 28
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev28_s0_20 :
    pcp057_evBoxOk 28
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp057_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨60, 61, 2, 9, 3, 1⟩, ⟨61, 63, 2, 9, 5, 1⟩,
   ⟨63, 65, 2, 9, 4, 1⟩, ⟨65, 67, 2, 8, 4, 1⟩, ⟨67, 69, 2, 8, 4, 1⟩, ⟨69, 71, 2, 7, 4, 1⟩,
   ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩, ⟨77, 79, 2, 5, 3, 1⟩,
   ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩,
   ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp057_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp057_m11 pcp057_m12 pcp057_m22
      pcp057_m11Col pcp057_m12Col pcp057_m22Col
      pcp057_hsI pcp057_hσI pcp057_heI
      28 48 1 192 4 58 2 pcp057_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev28_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp057_ev28_s0 :
    OnRect 515 517 1240 1250 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 28
        58 2 192 4) :=
  pcp057_evenSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp057_ev28_s0_boxes rfl pcp057_ev28_s0_ok

theorem pcp057_ev30_s0_0 :
    pcp057_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_1 :
    pcp057_evBoxOk 30
      ⟨63, 65, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_2 :
    pcp057_evBoxOk 30
      ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_3 :
    pcp057_evBoxOk 30
      ⟨67, 69, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_4 :
    pcp057_evBoxOk 30
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_5 :
    pcp057_evBoxOk 30
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_6 :
    pcp057_evBoxOk 30
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_7 :
    pcp057_evBoxOk 30
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_8 :
    pcp057_evBoxOk 30
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_9 :
    pcp057_evBoxOk 30
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_10 :
    pcp057_evBoxOk 30
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_11 :
    pcp057_evBoxOk 30
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_12 :
    pcp057_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_13 :
    pcp057_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_14 :
    pcp057_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_15 :
    pcp057_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_16 :
    pcp057_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp057_ev30_s0_17 :
    pcp057_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp057_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 65, 2, 9, 4, 1⟩, ⟨65, 67, 2, 8, 4, 1⟩, ⟨67, 69, 2, 8, 4, 1⟩,
   ⟨69, 71, 2, 7, 4, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp057_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp057_m11 pcp057_m12 pcp057_m22
      pcp057_m11Col pcp057_m12Col pcp057_m22Col
      pcp057_hsI pcp057_hσI pcp057_heI
      30 48 1 192 4 62 2 pcp057_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp057_ev30_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp057_ev30_s0 :
    OnRect 515 517 1240 1250 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 30
        62 2 192 4) :=
  pcp057_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp057_ev30_s0_boxes rfl pcp057_ev30_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
