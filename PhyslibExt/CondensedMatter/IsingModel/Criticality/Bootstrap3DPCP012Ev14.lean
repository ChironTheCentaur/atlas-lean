/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP012Core

/-!
# Parent Even Continuum Chunk 14 for `[5177/10000,324/625]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp012_ev36_s0_0 :
    pcp012_evBoxOk 36
      ⟨74, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_1 :
    pcp012_evBoxOk 36
      ⟨75, 76, 2, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_2 :
    pcp012_evBoxOk 36
      ⟨76, 77, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_3 :
    pcp012_evBoxOk 36
      ⟨77, 78, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_4 :
    pcp012_evBoxOk 36
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_5 :
    pcp012_evBoxOk 36
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_6 :
    pcp012_evBoxOk 36
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_7 :
    pcp012_evBoxOk 36
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_8 :
    pcp012_evBoxOk 36
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_9 :
    pcp012_evBoxOk 36
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_10 :
    pcp012_evBoxOk 36
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_11 :
    pcp012_evBoxOk 36
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev36_s0_12 :
    pcp012_evBoxOk 36
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev36_s0_boxes : List EvenFastBox :=
  [⟨74, 75, 2, 6, 4, 0⟩, ⟨75, 76, 2, 6, 3, 0⟩, ⟨76, 77, 2, 5, 3, 0⟩, ⟨77, 78, 2, 5, 3, 0⟩,
   ⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp012_ev36_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      36 48 1 48 1 74 2 pcp012_ev36_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev36_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev36_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 36
        74 2 48 1) :=
  pcp012_evenSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp012_ev36_s0_boxes rfl pcp012_ev36_s0_ok

theorem pcp012_ev38_s0_0 :
    pcp012_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_1 :
    pcp012_evBoxOk 38
      ⟨79, 80, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_2 :
    pcp012_evBoxOk 38
      ⟨40, 41, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_3 :
    pcp012_evBoxOk 38
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_4 :
    pcp012_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_5 :
    pcp012_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_6 :
    pcp012_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_7 :
    pcp012_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_8 :
    pcp012_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev38_s0_9 :
    pcp012_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 0⟩, ⟨79, 80, 2, 5, 3, 0⟩, ⟨40, 41, 1, 4, 4, 1⟩, ⟨41, 42, 1, 4, 4, 1⟩,
   ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 0⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp012_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      38 48 1 48 1 78 2 pcp012_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev38_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 38
        78 2 48 1) :=
  pcp012_evenSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp012_ev38_s0_boxes rfl pcp012_ev38_s0_ok

theorem pcp012_ev40_s0_0 :
    pcp012_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_1 :
    pcp012_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_2 :
    pcp012_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_3 :
    pcp012_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_4 :
    pcp012_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_5 :
    pcp012_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_6 :
    pcp012_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev40_s0_7 :
    pcp012_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp012_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      40 48 1 192 4 82 2 pcp012_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev40_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 40
        82 2 192 4) :=
  pcp012_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp012_ev40_s0_boxes rfl pcp012_ev40_s0_ok

theorem pcp012_ev42_s0_0 :
    pcp012_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev42_s0_1 :
    pcp012_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev42_s0_2 :
    pcp012_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev42_s0_3 :
    pcp012_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev42_s0_4 :
    pcp012_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev42_s0_5 :
    pcp012_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp012_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      42 48 1 192 4 86 2 pcp012_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev42_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 42
        86 2 192 4) :=
  pcp012_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp012_ev42_s0_boxes rfl pcp012_ev42_s0_ok

theorem pcp012_ev44_s0_0 :
    pcp012_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp012_ev44_s0_1 :
    pcp012_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp012_ev44_s0_2 :
    pcp012_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp012_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp012_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      44 48 1 48 1 45 1 pcp012_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev44_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 44
        45 1 48 1) :=
  pcp012_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp012_ev44_s0_boxes rfl pcp012_ev44_s0_ok

theorem pcp012_ev46_s0_0 :
    pcp012_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp012_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp012_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp012_m11 pcp012_m12 pcp012_m22
      pcp012_m11Col pcp012_m12Col pcp012_m22Col
      pcp012_hsI pcp012_hσI pcp012_heI
      46 48 1 48 1 47 1 pcp012_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp012_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp012_ev46_s0 :
    OnRect 5177 5184 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 46
        47 1 48 1) :=
  pcp012_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp012_ev46_s0_boxes rfl pcp012_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
