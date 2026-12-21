/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP050Core

/-!
# Parent Even Continuum Chunk 10 for `[5177/10000,324/625]x[3499/2500,6999/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp050_ev26_s0_0 :
    pcp050_evBoxOk 26
      ⟨54, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_1 :
    pcp050_evBoxOk 26
      ⟨55, 56, 2, 11, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_2 :
    pcp050_evBoxOk 26
      ⟨56, 57, 2, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_3 :
    pcp050_evBoxOk 26
      ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_4 :
    pcp050_evBoxOk 26
      ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_5 :
    pcp050_evBoxOk 26
      ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_6 :
    pcp050_evBoxOk 26
      ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_7 :
    pcp050_evBoxOk 26
      ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_8 :
    pcp050_evBoxOk 26
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_9 :
    pcp050_evBoxOk 26
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_10 :
    pcp050_evBoxOk 26
      ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_11 :
    pcp050_evBoxOk 26
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_12 :
    pcp050_evBoxOk 26
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_13 :
    pcp050_evBoxOk 26
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_14 :
    pcp050_evBoxOk 26
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_15 :
    pcp050_evBoxOk 26
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_16 :
    pcp050_evBoxOk 26
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_17 :
    pcp050_evBoxOk 26
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_18 :
    pcp050_evBoxOk 26
      ⟨36, 37, 1, 6, 5, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_19 :
    pcp050_evBoxOk 26
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_20 :
    pcp050_evBoxOk 26
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_21 :
    pcp050_evBoxOk 26
      ⟨39, 40, 1, 5, 5, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_22 :
    pcp050_evBoxOk 26
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_23 :
    pcp050_evBoxOk 26
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_24 :
    pcp050_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_25 :
    pcp050_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_26 :
    pcp050_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_27 :
    pcp050_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_28 :
    pcp050_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev26_s0_29 :
    pcp050_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev26_s0_boxes : List EvenFastBox :=
  [⟨54, 55, 2, 11, 4, 1⟩, ⟨55, 56, 2, 11, 4, 0⟩, ⟨56, 57, 2, 10, 4, 0⟩, ⟨57, 58, 2, 10, 3, 0⟩,
   ⟨58, 59, 2, 10, 3, 0⟩, ⟨59, 60, 2, 10, 3, 0⟩, ⟨60, 61, 2, 9, 3, 0⟩, ⟨61, 62, 2, 9, 3, 0⟩,
   ⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨64, 65, 2, 8, 3, 0⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨36, 37, 1, 6, 5, 1⟩, ⟨37, 38, 1, 6, 4, 1⟩,
   ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 5, 0⟩, ⟨40, 41, 1, 4, 4, 0⟩, ⟨41, 42, 1, 4, 4, 0⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      26 48 1 48 1 54 2 pcp050_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev26_s0_29 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev26_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 26
        54 2 48 1) :=
  pcp050_evenSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp050_ev26_s0_boxes rfl pcp050_ev26_s0_ok

theorem pcp050_ev28_s0_0 :
    pcp050_evBoxOk 28
      ⟨58, 59, 2, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_1 :
    pcp050_evBoxOk 28
      ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_2 :
    pcp050_evBoxOk 28
      ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_3 :
    pcp050_evBoxOk 28
      ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_4 :
    pcp050_evBoxOk 28
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_5 :
    pcp050_evBoxOk 28
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_6 :
    pcp050_evBoxOk 28
      ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_7 :
    pcp050_evBoxOk 28
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_8 :
    pcp050_evBoxOk 28
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_9 :
    pcp050_evBoxOk 28
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_10 :
    pcp050_evBoxOk 28
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_11 :
    pcp050_evBoxOk 28
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_12 :
    pcp050_evBoxOk 28
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_13 :
    pcp050_evBoxOk 28
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_14 :
    pcp050_evBoxOk 28
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_15 :
    pcp050_evBoxOk 28
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_16 :
    pcp050_evBoxOk 28
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_17 :
    pcp050_evBoxOk 28
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_18 :
    pcp050_evBoxOk 28
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_19 :
    pcp050_evBoxOk 28
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_20 :
    pcp050_evBoxOk 28
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_21 :
    pcp050_evBoxOk 28
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_22 :
    pcp050_evBoxOk 28
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_23 :
    pcp050_evBoxOk 28
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_24 :
    pcp050_evBoxOk 28
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev28_s0_25 :
    pcp050_evBoxOk 28
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 4, 0⟩, ⟨59, 60, 2, 10, 3, 0⟩, ⟨60, 61, 2, 9, 3, 0⟩, ⟨61, 62, 2, 9, 3, 0⟩,
   ⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨64, 65, 2, 8, 3, 0⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 4, 0⟩,
   ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp050_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      28 48 1 192 4 58 2 pcp050_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev28_s0_25 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev28_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 28
        58 2 192 4) :=
  pcp050_evenSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp050_ev28_s0_boxes rfl pcp050_ev28_s0_ok

theorem pcp050_ev30_s0_0 :
    pcp050_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_1 :
    pcp050_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_2 :
    pcp050_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_3 :
    pcp050_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_4 :
    pcp050_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_5 :
    pcp050_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_6 :
    pcp050_evBoxOk 30
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_7 :
    pcp050_evBoxOk 30
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_8 :
    pcp050_evBoxOk 30
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_9 :
    pcp050_evBoxOk 30
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_10 :
    pcp050_evBoxOk 30
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_11 :
    pcp050_evBoxOk 30
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_12 :
    pcp050_evBoxOk 30
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_13 :
    pcp050_evBoxOk 30
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_14 :
    pcp050_evBoxOk 30
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_15 :
    pcp050_evBoxOk 30
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_16 :
    pcp050_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_17 :
    pcp050_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_18 :
    pcp050_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_19 :
    pcp050_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_20 :
    pcp050_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev30_s0_21 :
    pcp050_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 0⟩, ⟨63, 64, 2, 9, 3, 0⟩, ⟨64, 65, 2, 8, 3, 0⟩, ⟨65, 66, 2, 8, 3, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 4, 0⟩,
   ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp050_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      30 48 1 192 4 62 2 pcp050_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev30_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev30_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 30
        62 2 192 4) :=
  pcp050_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp050_ev30_s0_boxes rfl pcp050_ev30_s0_ok

theorem pcp050_ev32_s0_0 :
    pcp050_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_1 :
    pcp050_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_2 :
    pcp050_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_3 :
    pcp050_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_4 :
    pcp050_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_5 :
    pcp050_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_6 :
    pcp050_evBoxOk 32
      ⟨36, 37, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_7 :
    pcp050_evBoxOk 32
      ⟨37, 38, 1, 6, 5, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_8 :
    pcp050_evBoxOk 32
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_9 :
    pcp050_evBoxOk 32
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_10 :
    pcp050_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_11 :
    pcp050_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_12 :
    pcp050_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_13 :
    pcp050_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_14 :
    pcp050_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_15 :
    pcp050_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_16 :
    pcp050_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev32_s0_17 :
    pcp050_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨36, 37, 1, 6, 4, 1⟩, ⟨37, 38, 1, 6, 5, 0⟩,
   ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      32 48 1 48 1 66 2 pcp050_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev32_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev32_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 32
        66 2 48 1) :=
  pcp050_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp050_ev32_s0_boxes rfl pcp050_ev32_s0_ok

theorem pcp050_ev34_s0_0 :
    pcp050_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_1 :
    pcp050_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_2 :
    pcp050_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_3 :
    pcp050_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_4 :
    pcp050_evBoxOk 34
      ⟨37, 38, 1, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_5 :
    pcp050_evBoxOk 34
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_6 :
    pcp050_evBoxOk 34
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_7 :
    pcp050_evBoxOk 34
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_8 :
    pcp050_evBoxOk 34
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_9 :
    pcp050_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_10 :
    pcp050_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_11 :
    pcp050_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_12 :
    pcp050_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_13 :
    pcp050_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev34_s0_14 :
    pcp050_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨37, 38, 1, 6, 4, 1⟩, ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 4, 0⟩, ⟨40, 41, 1, 4, 4, 0⟩,
   ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      34 48 1 48 1 70 2 pcp050_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev34_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev34_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 34
        70 2 48 1) :=
  pcp050_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp050_ev34_s0_boxes rfl pcp050_ev34_s0_ok

theorem pcp050_ev36_s0_0 :
    pcp050_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_1 :
    pcp050_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_2 :
    pcp050_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_3 :
    pcp050_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_4 :
    pcp050_evBoxOk 36
      ⟨40, 41, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_5 :
    pcp050_evBoxOk 36
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_6 :
    pcp050_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_7 :
    pcp050_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_8 :
    pcp050_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_9 :
    pcp050_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_10 :
    pcp050_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev36_s0_11 :
    pcp050_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 0⟩,
   ⟨40, 41, 1, 4, 4, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      36 48 1 48 1 74 2 pcp050_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev36_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 36
        74 2 48 1) :=
  pcp050_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp050_ev36_s0_boxes rfl pcp050_ev36_s0_ok

theorem pcp050_ev38_s0_0 :
    pcp050_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_1 :
    pcp050_evBoxOk 38
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_2 :
    pcp050_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_3 :
    pcp050_evBoxOk 38
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_4 :
    pcp050_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_5 :
    pcp050_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_6 :
    pcp050_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_7 :
    pcp050_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_8 :
    pcp050_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev38_s0_9 :
    pcp050_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp050_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      38 48 1 192 4 78 2 pcp050_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev38_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 38
        78 2 192 4) :=
  pcp050_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp050_ev38_s0_boxes rfl pcp050_ev38_s0_ok

theorem pcp050_ev40_s0_0 :
    pcp050_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_1 :
    pcp050_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_2 :
    pcp050_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_3 :
    pcp050_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_4 :
    pcp050_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_5 :
    pcp050_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_6 :
    pcp050_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev40_s0_7 :
    pcp050_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp050_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      40 48 1 192 4 82 2 pcp050_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev40_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 40
        82 2 192 4) :=
  pcp050_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp050_ev40_s0_boxes rfl pcp050_ev40_s0_ok

theorem pcp050_ev42_s0_0 :
    pcp050_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp050_ev42_s0_1 :
    pcp050_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev42_s0_2 :
    pcp050_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev42_s0_3 :
    pcp050_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev42_s0_4 :
    pcp050_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      42 48 1 48 1 43 1 pcp050_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev42_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 42
        43 1 48 1) :=
  pcp050_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp050_ev42_s0_boxes rfl pcp050_ev42_s0_ok

theorem pcp050_ev44_s0_0 :
    pcp050_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev44_s0_1 :
    pcp050_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp050_ev44_s0_2 :
    pcp050_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      44 48 1 48 1 45 1 pcp050_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev44_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 44
        45 1 48 1) :=
  pcp050_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp050_ev44_s0_boxes rfl pcp050_ev44_s0_ok

theorem pcp050_ev46_s0_0 :
    pcp050_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp050_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp050_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp050_m11 pcp050_m12 pcp050_m22
      pcp050_m11Col pcp050_m12Col pcp050_m22Col
      pcp050_hsI pcp050_hσI pcp050_heI
      46 48 1 48 1 47 1 pcp050_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp050_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp050_ev46_s0 :
    OnRect 5177 5184 13996 13998 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 46
        47 1 48 1) :=
  pcp050_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp050_ev46_s0_boxes rfl pcp050_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
