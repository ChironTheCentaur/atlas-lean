/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Even Continuum Chunk 12 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_ev30_s0_0 :
    pcp000_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_1 :
    pcp000_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_2 :
    pcp000_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_3 :
    pcp000_evBoxOk 30
      ⟨65, 66, 2, 8, 5, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_4 :
    pcp000_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_5 :
    pcp000_evBoxOk 30
      ⟨67, 68, 2, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_6 :
    pcp000_evBoxOk 30
      ⟨68, 69, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_7 :
    pcp000_evBoxOk 30
      ⟨69, 71, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_8 :
    pcp000_evBoxOk 30
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_9 :
    pcp000_evBoxOk 30
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_10 :
    pcp000_evBoxOk 30
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_11 :
    pcp000_evBoxOk 30
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_12 :
    pcp000_evBoxOk 30
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_13 :
    pcp000_evBoxOk 30
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_14 :
    pcp000_evBoxOk 30
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_15 :
    pcp000_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_16 :
    pcp000_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_17 :
    pcp000_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_18 :
    pcp000_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_19 :
    pcp000_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev30_s0_20 :
    pcp000_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 66, 2, 8, 5, 0⟩,
   ⟨66, 67, 2, 8, 3, 0⟩, ⟨67, 68, 2, 8, 3, 0⟩, ⟨68, 69, 2, 7, 3, 0⟩, ⟨69, 71, 2, 7, 4, 1⟩,
   ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩, ⟨77, 79, 2, 5, 4, 0⟩,
   ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩,
   ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp000_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      30 48 1 192 4 62 2 pcp000_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev30_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev30_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 30
        62 2 192 4) :=
  pcp000_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp000_ev30_s0_boxes rfl pcp000_ev30_s0_ok

theorem pcp000_ev32_s0_0 :
    pcp000_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_1 :
    pcp000_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_2 :
    pcp000_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_3 :
    pcp000_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_4 :
    pcp000_evBoxOk 32
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_5 :
    pcp000_evBoxOk 32
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_6 :
    pcp000_evBoxOk 32
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_7 :
    pcp000_evBoxOk 32
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_8 :
    pcp000_evBoxOk 32
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_9 :
    pcp000_evBoxOk 32
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_10 :
    pcp000_evBoxOk 32
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_11 :
    pcp000_evBoxOk 32
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_12 :
    pcp000_evBoxOk 32
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_13 :
    pcp000_evBoxOk 32
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_14 :
    pcp000_evBoxOk 32
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_15 :
    pcp000_evBoxOk 32
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_16 :
    pcp000_evBoxOk 32
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev32_s0_17 :
    pcp000_evBoxOk 32
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 4, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp000_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      32 48 1 192 4 66 2 pcp000_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev32_s0_17 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev32_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 32
        66 2 192 4) :=
  pcp000_evenSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp000_ev32_s0_boxes rfl pcp000_ev32_s0_ok

theorem pcp000_ev34_s0_0 :
    pcp000_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_1 :
    pcp000_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_2 :
    pcp000_evBoxOk 34
      ⟨72, 73, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_3 :
    pcp000_evBoxOk 34
      ⟨73, 75, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_4 :
    pcp000_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_5 :
    pcp000_evBoxOk 34
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_6 :
    pcp000_evBoxOk 34
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_7 :
    pcp000_evBoxOk 34
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_8 :
    pcp000_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_9 :
    pcp000_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_10 :
    pcp000_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_11 :
    pcp000_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_12 :
    pcp000_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_13 :
    pcp000_evBoxOk 34
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev34_s0_14 :
    pcp000_evBoxOk 34
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 4, 0⟩, ⟨73, 75, 2, 6, 4, 1⟩,
   ⟨75, 77, 2, 6, 4, 1⟩, ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 4, 0⟩,
   ⟨83, 85, 2, 4, 3, 0⟩, ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩,
   ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp000_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      34 48 1 192 4 70 2 pcp000_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev34_s0_14 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev34_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 34
        70 2 192 4) :=
  pcp000_evenSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp000_ev34_s0_boxes rfl pcp000_ev34_s0_ok

theorem pcp000_ev36_s0_0 :
    pcp000_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_1 :
    pcp000_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_2 :
    pcp000_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_3 :
    pcp000_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_4 :
    pcp000_evBoxOk 36
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_5 :
    pcp000_evBoxOk 36
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_6 :
    pcp000_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_7 :
    pcp000_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_8 :
    pcp000_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_9 :
    pcp000_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_10 :
    pcp000_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev36_s0_11 :
    pcp000_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩,
   ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp000_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      36 48 1 48 1 74 2 pcp000_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev36_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 36
        74 2 48 1) :=
  pcp000_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp000_ev36_s0_boxes rfl pcp000_ev36_s0_ok

theorem pcp000_ev38_s0_0 :
    pcp000_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_1 :
    pcp000_evBoxOk 38
      ⟨79, 81, 2, 5, 5, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_2 :
    pcp000_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_3 :
    pcp000_evBoxOk 38
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_4 :
    pcp000_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_5 :
    pcp000_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_6 :
    pcp000_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_7 :
    pcp000_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev38_s0_8 :
    pcp000_evBoxOk 38
      ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp000_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 5, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 4, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨93, 96, 2, 1, 1, 1⟩]
theorem pcp000_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      38 48 1 96 2 78 2 pcp000_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev38_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 38
        78 2 96 2) :=
  pcp000_evenSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp000_ev38_s0_boxes rfl pcp000_ev38_s0_ok

theorem pcp000_ev40_s0_0 :
    pcp000_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_1 :
    pcp000_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_2 :
    pcp000_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_3 :
    pcp000_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_4 :
    pcp000_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_5 :
    pcp000_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_6 :
    pcp000_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev40_s0_7 :
    pcp000_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 0⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp000_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      40 48 1 192 4 82 2 pcp000_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev40_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 40
        82 2 192 4) :=
  pcp000_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp000_ev40_s0_boxes rfl pcp000_ev40_s0_ok

theorem pcp000_ev42_s0_0 :
    pcp000_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev42_s0_1 :
    pcp000_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev42_s0_2 :
    pcp000_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev42_s0_3 :
    pcp000_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev42_s0_4 :
    pcp000_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp000_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      42 48 1 48 1 43 1 pcp000_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev42_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 42
        43 1 48 1) :=
  pcp000_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp000_ev42_s0_boxes rfl pcp000_ev42_s0_ok

theorem pcp000_ev44_s0_0 :
    pcp000_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp000_ev44_s0_1 :
    pcp000_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp000_ev44_s0_2 :
    pcp000_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp000_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp000_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      44 48 1 48 1 45 1 pcp000_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev44_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 44
        45 1 48 1) :=
  pcp000_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp000_ev44_s0_boxes rfl pcp000_ev44_s0_ok

theorem pcp000_ev46_s0_0 :
    pcp000_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp000_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp000_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp000_m11 pcp000_m12 pcp000_m22
      pcp000_m11Col pcp000_m12Col pcp000_m22Col
      pcp000_hsI pcp000_hσI pcp000_heI
      46 48 1 48 1 47 1 pcp000_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp000_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp000_ev46_s0 :
    OnRect 2060 2068 5568 5577 4000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 46
        47 1 48 1) :=
  pcp000_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp000_ev46_s0_boxes rfl pcp000_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
