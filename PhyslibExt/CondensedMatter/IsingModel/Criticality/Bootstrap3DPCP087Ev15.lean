/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP087Core

/-!
# Parent Even Continuum Chunk 15 for `[64/125,1027/2000]x[87/64,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp087_ev36_s0_0 :
    pcp087_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_1 :
    pcp087_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_2 :
    pcp087_evBoxOk 36
      ⟨38, 39, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_3 :
    pcp087_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_4 :
    pcp087_evBoxOk 36
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_5 :
    pcp087_evBoxOk 36
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_6 :
    pcp087_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_7 :
    pcp087_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_8 :
    pcp087_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_9 :
    pcp087_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_10 :
    pcp087_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev36_s0_11 :
    pcp087_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp087_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨38, 39, 1, 5, 4, 1⟩, ⟨39, 40, 1, 5, 4, 1⟩,
   ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp087_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp087_m11 pcp087_m12 pcp087_m22
      pcp087_m11Col pcp087_m12Col pcp087_m22Col
      pcp087_hsI pcp087_hσI pcp087_heI
      36 48 1 48 1 74 2 pcp087_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev36_s0_11 <|
  checkEvenSegFast_nil (by decide)

theorem pcp087_ev36_s0 :
    OnRect 4096 4108 10875 10920 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 36
        74 2 48 1) :=
  pcp087_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp087_ev36_s0_boxes rfl pcp087_ev36_s0_ok

theorem pcp087_ev38_s0_0 :
    pcp087_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_1 :
    pcp087_evBoxOk 38
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_2 :
    pcp087_evBoxOk 38
      ⟨81, 83, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_3 :
    pcp087_evBoxOk 38
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_4 :
    pcp087_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_5 :
    pcp087_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_6 :
    pcp087_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_7 :
    pcp087_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_8 :
    pcp087_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev38_s0_9 :
    pcp087_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp087_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 4, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp087_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp087_m11 pcp087_m12 pcp087_m22
      pcp087_m11Col pcp087_m12Col pcp087_m22Col
      pcp087_hsI pcp087_hσI pcp087_heI
      38 48 1 192 4 78 2 pcp087_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp087_ev38_s0 :
    OnRect 4096 4108 10875 10920 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 38
        78 2 192 4) :=
  pcp087_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp087_ev38_s0_boxes rfl pcp087_ev38_s0_ok

theorem pcp087_ev40_s0_0 :
    pcp087_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev40_s0_1 :
    pcp087_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev40_s0_2 :
    pcp087_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev40_s0_3 :
    pcp087_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev40_s0_4 :
    pcp087_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev40_s0_5 :
    pcp087_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev40_s0_6 :
    pcp087_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp087_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp087_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp087_m11 pcp087_m12 pcp087_m22
      pcp087_m11Col pcp087_m12Col pcp087_m22Col
      pcp087_hsI pcp087_hσI pcp087_heI
      40 48 1 48 1 41 1 pcp087_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp087_ev40_s0 :
    OnRect 4096 4108 10875 10920 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 40
        41 1 48 1) :=
  pcp087_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp087_ev40_s0_boxes rfl pcp087_ev40_s0_ok

theorem pcp087_ev42_s0_0 :
    pcp087_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev42_s0_1 :
    pcp087_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev42_s0_2 :
    pcp087_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev42_s0_3 :
    pcp087_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev42_s0_4 :
    pcp087_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp087_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp087_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp087_m11 pcp087_m12 pcp087_m22
      pcp087_m11Col pcp087_m12Col pcp087_m22Col
      pcp087_hsI pcp087_hσI pcp087_heI
      42 48 1 48 1 43 1 pcp087_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp087_ev42_s0 :
    OnRect 4096 4108 10875 10920 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 42
        43 1 48 1) :=
  pcp087_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp087_ev42_s0_boxes rfl pcp087_ev42_s0_ok

theorem pcp087_ev44_s0_0 :
    pcp087_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev44_s0_1 :
    pcp087_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp087_ev44_s0_2 :
    pcp087_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp087_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp087_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp087_m11 pcp087_m12 pcp087_m22
      pcp087_m11Col pcp087_m12Col pcp087_m22Col
      pcp087_hsI pcp087_hσI pcp087_heI
      44 48 1 48 1 45 1 pcp087_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp087_ev44_s0 :
    OnRect 4096 4108 10875 10920 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 44
        45 1 48 1) :=
  pcp087_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp087_ev44_s0_boxes rfl pcp087_ev44_s0_ok

theorem pcp087_ev46_s0_0 :
    pcp087_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp087_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp087_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp087_m11 pcp087_m12 pcp087_m22
      pcp087_m11Col pcp087_m12Col pcp087_m22Col
      pcp087_hsI pcp087_hσI pcp087_heI
      46 48 1 48 1 47 1 pcp087_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp087_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp087_ev46_s0 :
    OnRect 4096 4108 10875 10920 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 46
        47 1 48 1) :=
  pcp087_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp087_ev46_s0_boxes rfl pcp087_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
