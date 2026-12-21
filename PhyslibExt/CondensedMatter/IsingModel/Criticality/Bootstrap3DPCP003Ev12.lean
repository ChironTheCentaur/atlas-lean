/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP003Core

/-!
# Parent Even Continuum Chunk 12 for `[517/1000,5177/10000]x[1399/1000,6997/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp003_ev30_s0_0 :
    pcp003_evBoxOk 30
      ⟨62, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_1 :
    pcp003_evBoxOk 30
      ⟨63, 64, 2, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_2 :
    pcp003_evBoxOk 30
      ⟨64, 65, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_3 :
    pcp003_evBoxOk 30
      ⟨65, 66, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_4 :
    pcp003_evBoxOk 30
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_5 :
    pcp003_evBoxOk 30
      ⟨67, 68, 2, 8, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_6 :
    pcp003_evBoxOk 30
      ⟨68, 69, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_7 :
    pcp003_evBoxOk 30
      ⟨69, 70, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_8 :
    pcp003_evBoxOk 30
      ⟨70, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_9 :
    pcp003_evBoxOk 30
      ⟨71, 72, 2, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_10 :
    pcp003_evBoxOk 30
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_11 :
    pcp003_evBoxOk 30
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_12 :
    pcp003_evBoxOk 30
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_13 :
    pcp003_evBoxOk 30
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_14 :
    pcp003_evBoxOk 30
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_15 :
    pcp003_evBoxOk 30
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_16 :
    pcp003_evBoxOk 30
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_17 :
    pcp003_evBoxOk 30
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_18 :
    pcp003_evBoxOk 30
      ⟨41, 42, 1, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_19 :
    pcp003_evBoxOk 30
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_20 :
    pcp003_evBoxOk 30
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_21 :
    pcp003_evBoxOk 30
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_22 :
    pcp003_evBoxOk 30
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_23 :
    pcp003_evBoxOk 30
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev30_s0_24 :
    pcp003_evBoxOk 30
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 4, 1⟩, ⟨63, 64, 2, 9, 4, 1⟩, ⟨64, 65, 2, 8, 4, 1⟩, ⟨65, 66, 2, 8, 3, 1⟩,
   ⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 4, 0⟩, ⟨68, 69, 2, 7, 4, 0⟩, ⟨69, 70, 2, 7, 3, 0⟩,
   ⟨70, 71, 2, 7, 3, 0⟩, ⟨71, 72, 2, 7, 3, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩,
   ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp003_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      30 48 1 48 1 62 2 pcp003_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev30_s0_24 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev30_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 30
        62 2 48 1) :=
  pcp003_evenSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp003_ev30_s0_boxes rfl pcp003_ev30_s0_ok

theorem pcp003_ev32_s0_0 :
    pcp003_evBoxOk 32
      ⟨66, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_1 :
    pcp003_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_2 :
    pcp003_evBoxOk 32
      ⟨68, 69, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_3 :
    pcp003_evBoxOk 32
      ⟨69, 70, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_4 :
    pcp003_evBoxOk 32
      ⟨70, 71, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_5 :
    pcp003_evBoxOk 32
      ⟨71, 72, 2, 7, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_6 :
    pcp003_evBoxOk 32
      ⟨72, 73, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_7 :
    pcp003_evBoxOk 32
      ⟨73, 74, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_8 :
    pcp003_evBoxOk 32
      ⟨74, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_9 :
    pcp003_evBoxOk 32
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_10 :
    pcp003_evBoxOk 32
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_11 :
    pcp003_evBoxOk 32
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_12 :
    pcp003_evBoxOk 32
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_13 :
    pcp003_evBoxOk 32
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_14 :
    pcp003_evBoxOk 32
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_15 :
    pcp003_evBoxOk 32
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_16 :
    pcp003_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_17 :
    pcp003_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_18 :
    pcp003_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_19 :
    pcp003_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_20 :
    pcp003_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev32_s0_21 :
    pcp003_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 4, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨68, 69, 2, 7, 3, 1⟩, ⟨69, 70, 2, 7, 3, 1⟩,
   ⟨70, 71, 2, 7, 4, 0⟩, ⟨71, 72, 2, 7, 4, 0⟩, ⟨72, 73, 2, 6, 3, 0⟩, ⟨73, 74, 2, 6, 3, 0⟩,
   ⟨74, 75, 2, 6, 3, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩,
   ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp003_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      32 48 1 48 1 66 2 pcp003_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev32_s0_21 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev32_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 32
        66 2 48 1) :=
  pcp003_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp003_ev32_s0_boxes rfl pcp003_ev32_s0_ok

theorem pcp003_ev34_s0_0 :
    pcp003_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_1 :
    pcp003_evBoxOk 34
      ⟨71, 72, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_2 :
    pcp003_evBoxOk 34
      ⟨72, 73, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_3 :
    pcp003_evBoxOk 34
      ⟨73, 74, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_4 :
    pcp003_evBoxOk 34
      ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_5 :
    pcp003_evBoxOk 34
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_6 :
    pcp003_evBoxOk 34
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_7 :
    pcp003_evBoxOk 34
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_8 :
    pcp003_evBoxOk 34
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_9 :
    pcp003_evBoxOk 34
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_10 :
    pcp003_evBoxOk 34
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_11 :
    pcp003_evBoxOk 34
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_12 :
    pcp003_evBoxOk 34
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_13 :
    pcp003_evBoxOk 34
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_14 :
    pcp003_evBoxOk 34
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_15 :
    pcp003_evBoxOk 34
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_16 :
    pcp003_evBoxOk 34
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_17 :
    pcp003_evBoxOk 34
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev34_s0_18 :
    pcp003_evBoxOk 34
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 72, 2, 7, 3, 1⟩, ⟨72, 73, 2, 6, 3, 1⟩, ⟨73, 74, 2, 6, 4, 0⟩,
   ⟨74, 75, 2, 6, 4, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp003_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      34 48 1 48 1 70 2 pcp003_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev34_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev34_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 34
        70 2 48 1) :=
  pcp003_evenSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp003_ev34_s0_boxes rfl pcp003_ev34_s0_ok

theorem pcp003_ev36_s0_0 :
    pcp003_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_1 :
    pcp003_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_2 :
    pcp003_evBoxOk 36
      ⟨76, 77, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_3 :
    pcp003_evBoxOk 36
      ⟨77, 78, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_4 :
    pcp003_evBoxOk 36
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_5 :
    pcp003_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_6 :
    pcp003_evBoxOk 36
      ⟨80, 81, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_7 :
    pcp003_evBoxOk 36
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_8 :
    pcp003_evBoxOk 36
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_9 :
    pcp003_evBoxOk 36
      ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_10 :
    pcp003_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_11 :
    pcp003_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_12 :
    pcp003_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_13 :
    pcp003_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_14 :
    pcp003_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev36_s0_15 :
    pcp003_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 4, 0⟩, ⟨77, 78, 2, 5, 4, 0⟩,
   ⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨80, 81, 2, 4, 3, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 84, 2, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp003_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      36 48 1 48 1 74 2 pcp003_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev36_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev36_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 36
        74 2 48 1) :=
  pcp003_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp003_ev36_s0_boxes rfl pcp003_ev36_s0_ok

theorem pcp003_ev38_s0_0 :
    pcp003_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_1 :
    pcp003_evBoxOk 38
      ⟨79, 80, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_2 :
    pcp003_evBoxOk 38
      ⟨80, 81, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_3 :
    pcp003_evBoxOk 38
      ⟨81, 82, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_4 :
    pcp003_evBoxOk 38
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_5 :
    pcp003_evBoxOk 38
      ⟨83, 84, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_6 :
    pcp003_evBoxOk 38
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_7 :
    pcp003_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_8 :
    pcp003_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_9 :
    pcp003_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_10 :
    pcp003_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_11 :
    pcp003_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev38_s0_12 :
    pcp003_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 4, 0⟩, ⟨80, 81, 2, 4, 4, 0⟩, ⟨81, 82, 2, 4, 3, 0⟩,
   ⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 84, 2, 4, 3, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp003_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      38 48 1 192 4 78 2 pcp003_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev38_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev38_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 38
        78 2 192 4) :=
  pcp003_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp003_ev38_s0_boxes rfl pcp003_ev38_s0_ok

theorem pcp003_ev40_s0_0 :
    pcp003_evBoxOk 40
      ⟨82, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_1 :
    pcp003_evBoxOk 40
      ⟨83, 84, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_2 :
    pcp003_evBoxOk 40
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_3 :
    pcp003_evBoxOk 40
      ⟨85, 86, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_4 :
    pcp003_evBoxOk 40
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_5 :
    pcp003_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_6 :
    pcp003_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_7 :
    pcp003_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_8 :
    pcp003_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev40_s0_9 :
    pcp003_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 4, 0⟩, ⟨83, 84, 2, 4, 4, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 86, 2, 3, 3, 0⟩,
   ⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp003_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      40 48 1 192 4 82 2 pcp003_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev40_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev40_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 40
        82 2 192 4) :=
  pcp003_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp003_ev40_s0_boxes rfl pcp003_ev40_s0_ok

theorem pcp003_ev42_s0_0 :
    pcp003_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev42_s0_1 :
    pcp003_evBoxOk 42
      ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev42_s0_2 :
    pcp003_evBoxOk 42
      ⟨88, 89, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev42_s0_3 :
    pcp003_evBoxOk 42
      ⟨89, 90, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev42_s0_4 :
    pcp003_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev42_s0_5 :
    pcp003_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev42_s0_6 :
    pcp003_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp003_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 88, 2, 3, 3, 0⟩, ⟨88, 89, 2, 2, 2, 0⟩, ⟨89, 90, 2, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp003_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      42 48 1 48 1 86 2 pcp003_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev42_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev42_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 42
        86 2 48 1) :=
  pcp003_evenSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp003_ev42_s0_boxes rfl pcp003_ev42_s0_ok

theorem pcp003_ev44_s0_0 :
    pcp003_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev44_s0_1 :
    pcp003_evBoxOk 44
      ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev44_s0_2 :
    pcp003_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev44_s0_3 :
    pcp003_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp003_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 0⟩, ⟨91, 92, 2, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp003_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      44 48 1 48 1 90 2 pcp003_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev44_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev44_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 44
        90 2 48 1) :=
  pcp003_evenSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp003_ev44_s0_boxes rfl pcp003_ev44_s0_ok

theorem pcp003_ev46_s0_0 :
    pcp003_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp003_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp003_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      46 48 1 48 1 47 1 pcp003_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp003_ev46_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 46
        47 1 48 1) :=
  pcp003_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp003_ev46_s0_boxes rfl pcp003_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
