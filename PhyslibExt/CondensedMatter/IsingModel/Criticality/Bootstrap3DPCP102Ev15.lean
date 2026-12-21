/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Even Continuum Chunk 15 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_ev38_s0_0 :
    pcp102_evBoxOk 38
      ⟨78, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_1 :
    pcp102_evBoxOk 38
      ⟨79, 81, 2, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_2 :
    pcp102_evBoxOk 38
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_3 :
    pcp102_evBoxOk 38
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_4 :
    pcp102_evBoxOk 38
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_5 :
    pcp102_evBoxOk 38
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_6 :
    pcp102_evBoxOk 38
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_7 :
    pcp102_evBoxOk 38
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_8 :
    pcp102_evBoxOk 38
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev38_s0_9 :
    pcp102_evBoxOk 38
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp102_ev38_s0_boxes : List EvenFastBox :=
  [⟨78, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 4, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp102_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp102_m11 pcp102_m12 pcp102_m22
      pcp102_m11Col pcp102_m12Col pcp102_m22Col
      pcp102_hsI pcp102_hσI pcp102_heI
      38 48 1 192 4 78 2 pcp102_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev38_s0_9 <|
  checkEvenSegFast_nil (by decide)

theorem pcp102_ev38_s0 :
    OnRect 4108 4120 10845 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 38
        78 2 192 4) :=
  pcp102_evenSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp102_ev38_s0_boxes rfl pcp102_ev38_s0_ok

theorem pcp102_ev40_s0_0 :
    pcp102_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev40_s0_1 :
    pcp102_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev40_s0_2 :
    pcp102_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev40_s0_3 :
    pcp102_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev40_s0_4 :
    pcp102_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev40_s0_5 :
    pcp102_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev40_s0_6 :
    pcp102_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp102_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp102_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp102_m11 pcp102_m12 pcp102_m22
      pcp102_m11Col pcp102_m12Col pcp102_m22Col
      pcp102_hsI pcp102_hσI pcp102_heI
      40 48 1 48 1 41 1 pcp102_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp102_ev40_s0 :
    OnRect 4108 4120 10845 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 40
        41 1 48 1) :=
  pcp102_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp102_ev40_s0_boxes rfl pcp102_ev40_s0_ok

theorem pcp102_ev42_s0_0 :
    pcp102_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev42_s0_1 :
    pcp102_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev42_s0_2 :
    pcp102_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev42_s0_3 :
    pcp102_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev42_s0_4 :
    pcp102_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp102_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp102_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp102_m11 pcp102_m12 pcp102_m22
      pcp102_m11Col pcp102_m12Col pcp102_m22Col
      pcp102_hsI pcp102_hσI pcp102_heI
      42 48 1 48 1 43 1 pcp102_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp102_ev42_s0 :
    OnRect 4108 4120 10845 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 42
        43 1 48 1) :=
  pcp102_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp102_ev42_s0_boxes rfl pcp102_ev42_s0_ok

theorem pcp102_ev44_s0_0 :
    pcp102_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev44_s0_1 :
    pcp102_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp102_ev44_s0_2 :
    pcp102_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp102_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp102_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp102_m11 pcp102_m12 pcp102_m22
      pcp102_m11Col pcp102_m12Col pcp102_m22Col
      pcp102_hsI pcp102_hσI pcp102_heI
      44 48 1 48 1 45 1 pcp102_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp102_ev44_s0 :
    OnRect 4108 4120 10845 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 44
        45 1 48 1) :=
  pcp102_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp102_ev44_s0_boxes rfl pcp102_ev44_s0_ok

theorem pcp102_ev46_s0_0 :
    pcp102_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp102_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp102_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp102_m11 pcp102_m12 pcp102_m22
      pcp102_m11Col pcp102_m12Col pcp102_m22Col
      pcp102_hsI pcp102_hσI pcp102_heI
      46 48 1 48 1 47 1 pcp102_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp102_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp102_ev46_s0 :
    OnRect 4108 4120 10845 10890 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 46
        47 1 48 1) :=
  pcp102_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp102_ev46_s0_boxes rfl pcp102_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
