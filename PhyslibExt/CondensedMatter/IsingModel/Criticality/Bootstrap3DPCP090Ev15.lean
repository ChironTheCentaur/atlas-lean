/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Even Continuum Chunk 15 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_ev36_s0_0 :
    pcp090_evBoxOk 36
      ⟨74, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_1 :
    pcp090_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_2 :
    pcp090_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_3 :
    pcp090_evBoxOk 36
      ⟨77, 78, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_4 :
    pcp090_evBoxOk 36
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_5 :
    pcp090_evBoxOk 36
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_6 :
    pcp090_evBoxOk 36
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_7 :
    pcp090_evBoxOk 36
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_8 :
    pcp090_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_9 :
    pcp090_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_10 :
    pcp090_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_11 :
    pcp090_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_12 :
    pcp090_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev36_s0_13 :
    pcp090_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 3, 1⟩, ⟨75, 76, 2, 6, 3, 1⟩, ⟨76, 77, 2, 5, 3, 1⟩, ⟨77, 78, 2, 5, 3, 1⟩,
   ⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp090_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      36 48 1 48 1 74 2 pcp090_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev36_s0_13 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev36_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 36
        74 2 48 1) :=
  pcp090_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp090_ev36_s0_boxes rfl pcp090_ev36_s0_ok

theorem pcp090_ev38_s0_0 :
    pcp090_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_1 :
    pcp090_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_2 :
    pcp090_evBoxOk 38
      ⟨80, 81, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_3 :
    pcp090_evBoxOk 38
      ⟨81, 82, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_4 :
    pcp090_evBoxOk 38
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_5 :
    pcp090_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_6 :
    pcp090_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_7 :
    pcp090_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_8 :
    pcp090_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_9 :
    pcp090_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev38_s0_10 :
    pcp090_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 80, 2, 5, 3, 1⟩, ⟨80, 81, 2, 4, 3, 1⟩, ⟨81, 82, 2, 4, 3, 1⟩,
   ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp090_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      38 48 1 48 1 78 2 pcp090_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev38_s0_10 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev38_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 38
        78 2 48 1) :=
  pcp090_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp090_ev38_s0_boxes rfl pcp090_ev38_s0_ok

theorem pcp090_ev40_s0_0 :
    pcp090_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_1 :
    pcp090_evBoxOk 40
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_2 :
    pcp090_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_3 :
    pcp090_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_4 :
    pcp090_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_5 :
    pcp090_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_6 :
    pcp090_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev40_s0_7 :
    pcp090_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp090_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      40 48 1 48 1 82 2 pcp090_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev40_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 40
        82 2 48 1) :=
  pcp090_evenSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp090_ev40_s0_boxes rfl pcp090_ev40_s0_ok

theorem pcp090_ev42_s0_0 :
    pcp090_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev42_s0_1 :
    pcp090_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev42_s0_2 :
    pcp090_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev42_s0_3 :
    pcp090_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev42_s0_4 :
    pcp090_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev42_s0_5 :
    pcp090_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp090_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      42 48 1 192 4 86 2 pcp090_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev42_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 42
        86 2 192 4) :=
  pcp090_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp090_ev42_s0_boxes rfl pcp090_ev42_s0_ok

theorem pcp090_ev44_s0_0 :
    pcp090_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev44_s0_1 :
    pcp090_evBoxOk 44
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev44_s0_2 :
    pcp090_evBoxOk 44
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp090_ev44_s0_3 :
    pcp090_evBoxOk 44
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp090_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      44 48 1 192 4 90 2 pcp090_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev44_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev44_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 44
        90 2 192 4) :=
  pcp090_evenSeg 44 90 2 (by decide) 192 4 (by decide)
    pcp090_ev44_s0_boxes rfl pcp090_ev44_s0_ok

theorem pcp090_ev46_s0_0 :
    pcp090_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp090_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp090_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp090_m11 pcp090_m12 pcp090_m22
      pcp090_m11Col pcp090_m12Col pcp090_m22Col
      pcp090_hsI pcp090_hσI pcp090_heI
      46 48 1 48 1 47 1 pcp090_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp090_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp090_ev46_s0 :
    OnRect 4120 4136 11030 11055 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 46
        47 1 48 1) :=
  pcp090_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp090_ev46_s0_boxes rfl pcp090_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
