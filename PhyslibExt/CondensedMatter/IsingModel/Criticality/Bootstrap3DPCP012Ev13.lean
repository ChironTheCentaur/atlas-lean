/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP012Core

/-!
# Parent Even Continuum Chunk 13 for `[5177/10000,324/625]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp012_ev28_s0_0 :
    pcp012_evBoxOk 28
      ⟨58, 59, 2, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_1 :
    pcp012_evBoxOk 28
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_2 :
    pcp012_evBoxOk 28
      ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_3 :
    pcp012_evBoxOk 28
      ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_4 :
    pcp012_evBoxOk 28
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_5 :
    pcp012_evBoxOk 28
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_6 :
    pcp012_evBoxOk 28
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_7 :
    pcp012_evBoxOk 28
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_8 :
    pcp012_evBoxOk 28
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_9 :
    pcp012_evBoxOk 28
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_10 :
    pcp012_evBoxOk 28
      ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_11 :
    pcp012_evBoxOk 28
      ⟨69, 70, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_12 :
    pcp012_evBoxOk 28
      ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_13 :
    pcp012_evBoxOk 28
      ⟨71, 72, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_14 :
    pcp012_evBoxOk 28
      ⟨72, 73, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_15 :
    pcp012_evBoxOk 28
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_16 :
    pcp012_evBoxOk 28
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_17 :
    pcp012_evBoxOk 28
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_18 :
    pcp012_evBoxOk 28
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_19 :
    pcp012_evBoxOk 28
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_20 :
    pcp012_evBoxOk 28
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_21 :
    pcp012_evBoxOk 28
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_22 :
    pcp012_evBoxOk 28
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_23 :
    pcp012_evBoxOk 28
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_24 :
    pcp012_evBoxOk 28
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_25 :
    pcp012_evBoxOk 28
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_26 :
    pcp012_evBoxOk 28
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_27 :
    pcp012_evBoxOk 28
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_28 :
    pcp012_evBoxOk 28
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev28_s0_29 :
    pcp012_evBoxOk 28
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 4, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨60, 61, 2, 9, 3, 1⟩, ⟨61, 62, 2, 9, 3, 1⟩,
   ⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 4, 0⟩, ⟨69, 70, 2, 7, 4, 0⟩,
   ⟨70, 71, 2, 7, 4, 0⟩, ⟨71, 72, 2, 7, 4, 0⟩, ⟨72, 73, 2, 6, 4, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp012_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      28 48 1 192 4 58 2 pcp012_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev28_s0_29 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev28_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 28
        58 2 192 4) :=
  pcp012_evenSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp012_ev28_s0_boxes rfl pcp012_ev28_s0_ok

theorem pcp012_ev30_s0_0 :
    pcp012_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_1 :
    pcp012_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_2 :
    pcp012_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_3 :
    pcp012_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_4 :
    pcp012_evBoxOk 30
      ⟨66, 67, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_5 :
    pcp012_evBoxOk 30
      ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_6 :
    pcp012_evBoxOk 30
      ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_7 :
    pcp012_evBoxOk 30
      ⟨69, 70, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_8 :
    pcp012_evBoxOk 30
      ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_9 :
    pcp012_evBoxOk 30
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_10 :
    pcp012_evBoxOk 30
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_11 :
    pcp012_evBoxOk 30
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_12 :
    pcp012_evBoxOk 30
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_13 :
    pcp012_evBoxOk 30
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_14 :
    pcp012_evBoxOk 30
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_15 :
    pcp012_evBoxOk 30
      ⟨77, 79, 2, 5, 5, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_16 :
    pcp012_evBoxOk 30
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_17 :
    pcp012_evBoxOk 30
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_18 :
    pcp012_evBoxOk 30
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_19 :
    pcp012_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_20 :
    pcp012_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_21 :
    pcp012_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_22 :
    pcp012_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_23 :
    pcp012_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev30_s0_24 :
    pcp012_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 4, 0⟩, ⟨67, 68, 2, 8, 4, 0⟩, ⟨68, 69, 2, 7, 4, 0⟩, ⟨69, 70, 2, 7, 4, 0⟩,
   ⟨70, 71, 2, 7, 4, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 79, 2, 5, 5, 1⟩,
   ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp012_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      30 48 1 192 4 62 2 pcp012_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev30_s0_24 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev30_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 30
        62 2 192 4) :=
  pcp012_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp012_ev30_s0_boxes rfl pcp012_ev30_s0_ok

theorem pcp012_ev32_s0_0 :
    pcp012_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_1 :
    pcp012_evBoxOk 32
      ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_2 :
    pcp012_evBoxOk 32
      ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_3 :
    pcp012_evBoxOk 32
      ⟨69, 70, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_4 :
    pcp012_evBoxOk 32
      ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_5 :
    pcp012_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_6 :
    pcp012_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_7 :
    pcp012_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_8 :
    pcp012_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_9 :
    pcp012_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_10 :
    pcp012_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_11 :
    pcp012_evBoxOk 32
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_12 :
    pcp012_evBoxOk 32
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_13 :
    pcp012_evBoxOk 32
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_14 :
    pcp012_evBoxOk 32
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_15 :
    pcp012_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_16 :
    pcp012_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_17 :
    pcp012_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_18 :
    pcp012_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_19 :
    pcp012_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev32_s0_20 :
    pcp012_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 4, 0⟩, ⟨68, 69, 2, 7, 4, 0⟩, ⟨69, 70, 2, 7, 4, 0⟩,
   ⟨70, 71, 2, 7, 4, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 79, 2, 5, 4, 1⟩,
   ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp012_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      32 48 1 192 4 66 2 pcp012_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev32_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev32_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 32
        66 2 192 4) :=
  pcp012_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp012_ev32_s0_boxes rfl pcp012_ev32_s0_ok

theorem pcp012_ev34_s0_0 :
    pcp012_evBoxOk 34
      ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_1 :
    pcp012_evBoxOk 34
      ⟨71, 72, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_2 :
    pcp012_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_3 :
    pcp012_evBoxOk 34
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_4 :
    pcp012_evBoxOk 34
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_5 :
    pcp012_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_6 :
    pcp012_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_7 :
    pcp012_evBoxOk 34
      ⟨77, 79, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_8 :
    pcp012_evBoxOk 34
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_9 :
    pcp012_evBoxOk 34
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_10 :
    pcp012_evBoxOk 34
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_11 :
    pcp012_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_12 :
    pcp012_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_13 :
    pcp012_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_14 :
    pcp012_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_15 :
    pcp012_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev34_s0_16 :
    pcp012_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 4, 0⟩, ⟨71, 72, 2, 7, 4, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 79, 2, 5, 4, 1⟩,
   ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp012_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      34 48 1 192 4 70 2 pcp012_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev34_s0_16 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev34_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 34
        70 2 192 4) :=
  pcp012_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp012_ev34_s0_boxes rfl pcp012_ev34_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
