/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Even Continuum Chunk 14 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_ev40_s0_0 :
    pcp007_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_1 :
    pcp007_evBoxOk 40
      ⟨83, 84, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_2 :
    pcp007_evBoxOk 40
      ⟨84, 85, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_3 :
    pcp007_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_4 :
    pcp007_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_5 :
    pcp007_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_6 :
    pcp007_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_7 :
    pcp007_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev40_s0_8 :
    pcp007_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 4, 0⟩, ⟨84, 85, 2, 3, 3, 0⟩, ⟨85, 87, 2, 3, 3, 1⟩,
   ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩, ⟨186, 189, 4, 1, 1, 0⟩,
   ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp007_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      40 48 1 192 4 82 2 pcp007_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev40_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev40_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 40
        82 2 192 4) :=
  pcp007_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp007_ev40_s0_boxes rfl pcp007_ev40_s0_ok

theorem pcp007_ev42_s0_0 :
    pcp007_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev42_s0_1 :
    pcp007_evBoxOk 42
      ⟨87, 88, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev42_s0_2 :
    pcp007_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev42_s0_3 :
    pcp007_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev42_s0_4 :
    pcp007_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev42_s0_5 :
    pcp007_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 0⟩, ⟨87, 88, 2, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp007_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      42 48 1 48 1 86 2 pcp007_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev42_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 42
        86 2 48 1) :=
  pcp007_evenSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp007_ev42_s0_boxes rfl pcp007_ev42_s0_ok

theorem pcp007_ev44_s0_0 :
    pcp007_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev44_s0_1 :
    pcp007_evBoxOk 44
      ⟨91, 92, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev44_s0_2 :
    pcp007_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp007_ev44_s0_3 :
    pcp007_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 0⟩, ⟨91, 92, 2, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp007_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      44 48 1 48 1 90 2 pcp007_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev44_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev44_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 44
        90 2 48 1) :=
  pcp007_evenSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp007_ev44_s0_boxes rfl pcp007_ev44_s0_ok

theorem pcp007_ev46_s0_0 :
    pcp007_evBoxOk 46
      ⟨94, 95, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp007_ev46_s0_1 :
    pcp007_evBoxOk 46
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp007_ev46_s0_boxes : List EvenFastBox :=
  [⟨94, 95, 2, 1, 1, 0⟩, ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp007_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp007_m11 pcp007_m12 pcp007_m22
      pcp007_m11Col pcp007_m12Col pcp007_m22Col
      pcp007_hsI pcp007_hσI pcp007_heI
      46 48 1 96 2 94 2 pcp007_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev46_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp007_ev46_s0_1 <|
  checkEvenSegFast_nil (by decide)

theorem pcp007_ev46_s0 :
    OnRect 5170 5177 13975 13985 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 46
        94 2 96 2) :=
  pcp007_evenSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp007_ev46_s0_boxes rfl pcp007_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
