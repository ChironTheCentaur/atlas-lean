/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP058Core

/-!
# Parent Even Continuum Chunk 16 for `[103/200,517/1000]x[131/100,33/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp058_ev40_s0_0 :
    pcp058_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_1 :
    pcp058_evBoxOk 40
      ⟨83, 85, 2, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_2 :
    pcp058_evBoxOk 40
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_3 :
    pcp058_evBoxOk 40
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_4 :
    pcp058_evBoxOk 40
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_5 :
    pcp058_evBoxOk 40
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_6 :
    pcp058_evBoxOk 40
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev40_s0_7 :
    pcp058_evBoxOk 40
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp058_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 4, 1⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩,
   ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp058_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp058_m11 pcp058_m12 pcp058_m22
      pcp058_m11Col pcp058_m12Col pcp058_m22Col
      pcp058_hsI pcp058_hσI pcp058_heI
      40 48 1 192 4 82 2 pcp058_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev40_s0_7 <|
  checkEvenSegFast_nil (by decide)

theorem pcp058_ev40_s0 :
    OnRect 515 517 1310 1320 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 40
        82 2 192 4) :=
  pcp058_evenSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp058_ev40_s0_boxes rfl pcp058_ev40_s0_ok

theorem pcp058_ev42_s0_0 :
    pcp058_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev42_s0_1 :
    pcp058_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev42_s0_2 :
    pcp058_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev42_s0_3 :
    pcp058_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev42_s0_4 :
    pcp058_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev42_s0_5 :
    pcp058_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp058_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp058_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp058_m11 pcp058_m12 pcp058_m22
      pcp058_m11Col pcp058_m12Col pcp058_m22Col
      pcp058_hsI pcp058_hσI pcp058_heI
      42 48 1 192 4 86 2 pcp058_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp058_ev42_s0 :
    OnRect 515 517 1310 1320 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 42
        86 2 192 4) :=
  pcp058_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp058_ev42_s0_boxes rfl pcp058_ev42_s0_ok

theorem pcp058_ev44_s0_0 :
    pcp058_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev44_s0_1 :
    pcp058_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp058_ev44_s0_2 :
    pcp058_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp058_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp058_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp058_m11 pcp058_m12 pcp058_m22
      pcp058_m11Col pcp058_m12Col pcp058_m22Col
      pcp058_hsI pcp058_hσI pcp058_heI
      44 48 1 48 1 45 1 pcp058_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp058_ev44_s0 :
    OnRect 515 517 1310 1320 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 44
        45 1 48 1) :=
  pcp058_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp058_ev44_s0_boxes rfl pcp058_ev44_s0_ok

theorem pcp058_ev46_s0_0 :
    pcp058_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp058_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp058_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp058_m11 pcp058_m12 pcp058_m22
      pcp058_m11Col pcp058_m12Col pcp058_m22Col
      pcp058_hsI pcp058_hσI pcp058_heI
      46 48 1 48 1 47 1 pcp058_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp058_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp058_ev46_s0 :
    OnRect 515 517 1310 1320 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp058_alpha 48 1 46
        47 1 48 1) :=
  pcp058_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp058_ev46_s0_boxes rfl pcp058_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
