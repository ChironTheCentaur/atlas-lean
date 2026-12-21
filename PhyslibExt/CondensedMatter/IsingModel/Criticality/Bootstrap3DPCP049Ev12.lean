/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP049Core

/-!
# Parent Even Continuum Chunk 12 for `[517/1000,5177/10000]x[6993/5000,13991/10000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp049_ev30_s0_0 :
    pcp049_evBoxOk 30
      ⟨62, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_1 :
    pcp049_evBoxOk 30
      ⟨63, 64, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_2 :
    pcp049_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_3 :
    pcp049_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_4 :
    pcp049_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_5 :
    pcp049_evBoxOk 30
      ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_6 :
    pcp049_evBoxOk 30
      ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_7 :
    pcp049_evBoxOk 30
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_8 :
    pcp049_evBoxOk 30
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_9 :
    pcp049_evBoxOk 30
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_10 :
    pcp049_evBoxOk 30
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_11 :
    pcp049_evBoxOk 30
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_12 :
    pcp049_evBoxOk 30
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_13 :
    pcp049_evBoxOk 30
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_14 :
    pcp049_evBoxOk 30
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_15 :
    pcp049_evBoxOk 30
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_16 :
    pcp049_evBoxOk 30
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_17 :
    pcp049_evBoxOk 30
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_18 :
    pcp049_evBoxOk 30
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_19 :
    pcp049_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_20 :
    pcp049_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_21 :
    pcp049_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_22 :
    pcp049_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_23 :
    pcp049_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev30_s0_24 :
    pcp049_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 4, 1⟩, ⟨63, 64, 2, 9, 4, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 4, 0⟩, ⟨68, 69, 2, 7, 4, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp049_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      30 48 1 48 1 62 2 pcp049_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev30_s0_24 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev30_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 30
        62 2 48 1) :=
  pcp049_evenSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp049_ev30_s0_boxes rfl pcp049_ev30_s0_ok

theorem pcp049_ev32_s0_0 :
    pcp049_evBoxOk 32
      ⟨66, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_1 :
    pcp049_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_2 :
    pcp049_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_3 :
    pcp049_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_4 :
    pcp049_evBoxOk 32
      ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_5 :
    pcp049_evBoxOk 32
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_6 :
    pcp049_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_7 :
    pcp049_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_8 :
    pcp049_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_9 :
    pcp049_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_10 :
    pcp049_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_11 :
    pcp049_evBoxOk 32
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_12 :
    pcp049_evBoxOk 32
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_13 :
    pcp049_evBoxOk 32
      ⟨79, 81, 2, 5, 5, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_14 :
    pcp049_evBoxOk 32
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_15 :
    pcp049_evBoxOk 32
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_16 :
    pcp049_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_17 :
    pcp049_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_18 :
    pcp049_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_19 :
    pcp049_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_20 :
    pcp049_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev32_s0_21 :
    pcp049_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 4, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 4, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 81, 2, 5, 5, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp049_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      32 48 1 192 4 66 2 pcp049_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev32_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev32_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 32
        66 2 192 4) :=
  pcp049_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp049_ev32_s0_boxes rfl pcp049_ev32_s0_ok

theorem pcp049_ev34_s0_0 :
    pcp049_evBoxOk 34
      ⟨70, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_1 :
    pcp049_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_2 :
    pcp049_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_3 :
    pcp049_evBoxOk 34
      ⟨73, 74, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_4 :
    pcp049_evBoxOk 34
      ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_5 :
    pcp049_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_6 :
    pcp049_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_7 :
    pcp049_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_8 :
    pcp049_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_9 :
    pcp049_evBoxOk 34
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_10 :
    pcp049_evBoxOk 34
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_11 :
    pcp049_evBoxOk 34
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_12 :
    pcp049_evBoxOk 34
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_13 :
    pcp049_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_14 :
    pcp049_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_15 :
    pcp049_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_16 :
    pcp049_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_17 :
    pcp049_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev34_s0_18 :
    pcp049_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 4, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 4, 0⟩,
   ⟨74, 75, 2, 6, 4, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 83, 2, 4, 4, 1⟩,
   ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩,
   ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp049_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      34 48 1 192 4 70 2 pcp049_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev34_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev34_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 34
        70 2 192 4) :=
  pcp049_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp049_ev34_s0_boxes rfl pcp049_ev34_s0_ok

theorem pcp049_ev36_s0_0 :
    pcp049_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_1 :
    pcp049_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_2 :
    pcp049_evBoxOk 36
      ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_3 :
    pcp049_evBoxOk 36
      ⟨77, 78, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_4 :
    pcp049_evBoxOk 36
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_5 :
    pcp049_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_6 :
    pcp049_evBoxOk 36
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_7 :
    pcp049_evBoxOk 36
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_8 :
    pcp049_evBoxOk 36
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_9 :
    pcp049_evBoxOk 36
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_10 :
    pcp049_evBoxOk 36
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_11 :
    pcp049_evBoxOk 36
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_12 :
    pcp049_evBoxOk 36
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_13 :
    pcp049_evBoxOk 36
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_14 :
    pcp049_evBoxOk 36
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev36_s0_15 :
    pcp049_evBoxOk 36
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 4, 0⟩, ⟨77, 78, 2, 5, 4, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp049_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      36 48 1 192 4 74 2 pcp049_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev36_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev36_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 36
        74 2 192 4) :=
  pcp049_evenSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp049_ev36_s0_boxes rfl pcp049_ev36_s0_ok

theorem pcp049_ev38_s0_0 :
    pcp049_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_1 :
    pcp049_evBoxOk 38
      ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_2 :
    pcp049_evBoxOk 38
      ⟨80, 81, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_3 :
    pcp049_evBoxOk 38
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_4 :
    pcp049_evBoxOk 38
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_5 :
    pcp049_evBoxOk 38
      ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_6 :
    pcp049_evBoxOk 38
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_7 :
    pcp049_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_8 :
    pcp049_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_9 :
    pcp049_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_10 :
    pcp049_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_11 :
    pcp049_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev38_s0_12 :
    pcp049_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 4, 0⟩, ⟨80, 81, 2, 4, 4, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 84, 2, 4, 3, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp049_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      38 48 1 192 4 78 2 pcp049_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev38_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev38_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 38
        78 2 192 4) :=
  pcp049_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp049_ev38_s0_boxes rfl pcp049_ev38_s0_ok

theorem pcp049_ev40_s0_0 :
    pcp049_evBoxOk 40
      ⟨82, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_1 :
    pcp049_evBoxOk 40
      ⟨83, 84, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_2 :
    pcp049_evBoxOk 40
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_3 :
    pcp049_evBoxOk 40
      ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_4 :
    pcp049_evBoxOk 40
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_5 :
    pcp049_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_6 :
    pcp049_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_7 :
    pcp049_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_8 :
    pcp049_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev40_s0_9 :
    pcp049_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 4, 0⟩, ⟨83, 84, 2, 4, 4, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 86, 2, 3, 3, 0⟩,
   ⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp049_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      40 48 1 192 4 82 2 pcp049_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev40_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev40_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 40
        82 2 192 4) :=
  pcp049_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp049_ev40_s0_boxes rfl pcp049_ev40_s0_ok

theorem pcp049_ev42_s0_0 :
    pcp049_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev42_s0_1 :
    pcp049_evBoxOk 42
      ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev42_s0_2 :
    pcp049_evBoxOk 42
      ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev42_s0_3 :
    pcp049_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev42_s0_4 :
    pcp049_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev42_s0_5 :
    pcp049_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev42_s0_6 :
    pcp049_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 88, 2, 3, 3, 0⟩, ⟨88, 89, 2, 2, 2, 0⟩, ⟨89, 91, 2, 2, 2, 1⟩,
   ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp049_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      42 48 1 192 4 86 2 pcp049_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev42_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev42_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 42
        86 2 192 4) :=
  pcp049_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp049_ev42_s0_boxes rfl pcp049_ev42_s0_ok

theorem pcp049_ev44_s0_0 :
    pcp049_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev44_s0_1 :
    pcp049_evBoxOk 44
      ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev44_s0_2 :
    pcp049_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp049_ev44_s0_3 :
    pcp049_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp049_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 0⟩, ⟨91, 92, 2, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp049_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      44 48 1 48 1 90 2 pcp049_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev44_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev44_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 44
        90 2 48 1) :=
  pcp049_evenSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp049_ev44_s0_boxes rfl pcp049_ev44_s0_ok

theorem pcp049_ev46_s0_0 :
    pcp049_evBoxOk 46
      ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp049_ev46_s0_1 :
    pcp049_evBoxOk 46
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp049_ev46_s0_boxes : List EvenFastBox :=
  [⟨94, 95, 2, 1, 1, 0⟩, ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp049_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp049_m11 pcp049_m12 pcp049_m22
      pcp049_m11Col pcp049_m12Col pcp049_m22Col
      pcp049_hsI pcp049_hσI pcp049_heI
      46 48 1 96 2 94 2 pcp049_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev46_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp049_ev46_s0_1 <|
  checkEvenSegFast_nil (by decide)

theorem pcp049_ev46_s0 :
    OnRect 5170 5177 13986 13991 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 46
        94 2 96 2) :=
  pcp049_evenSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp049_ev46_s0_boxes rfl pcp049_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
