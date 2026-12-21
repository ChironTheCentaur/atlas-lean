/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP059Core

/-!
# Parent Even Continuum Chunk 14 for `[517/1000,324/625]x[651/500,2619/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp059_ev38_s0_0 :
    pcp059_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_1 :
    pcp059_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_2 :
    pcp059_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_3 :
    pcp059_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_4 :
    pcp059_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_5 :
    pcp059_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_6 :
    pcp059_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_7 :
    pcp059_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev38_s0_8 :
    pcp059_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp059_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp059_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp059_m11 pcp059_m12 pcp059_m22
      pcp059_m11Col pcp059_m12Col pcp059_m22Col
      pcp059_hsI pcp059_hσI pcp059_heI
      38 48 1 48 1 39 1 pcp059_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp059_ev38_s0 :
    OnRect 5170 5184 13020 13095 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 38
        39 1 48 1) :=
  pcp059_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp059_ev38_s0_boxes rfl pcp059_ev38_s0_ok

theorem pcp059_ev40_s0_0 :
    pcp059_evBoxOk 40
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev40_s0_1 :
    pcp059_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev40_s0_2 :
    pcp059_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev40_s0_3 :
    pcp059_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev40_s0_4 :
    pcp059_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev40_s0_5 :
    pcp059_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev40_s0_6 :
    pcp059_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp059_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp059_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp059_m11 pcp059_m12 pcp059_m22
      pcp059_m11Col pcp059_m12Col pcp059_m22Col
      pcp059_hsI pcp059_hσI pcp059_heI
      40 48 1 48 1 41 1 pcp059_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp059_ev40_s0 :
    OnRect 5170 5184 13020 13095 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 40
        41 1 48 1) :=
  pcp059_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp059_ev40_s0_boxes rfl pcp059_ev40_s0_ok

theorem pcp059_ev42_s0_0 :
    pcp059_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev42_s0_1 :
    pcp059_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev42_s0_2 :
    pcp059_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev42_s0_3 :
    pcp059_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp059_ev42_s0_4 :
    pcp059_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp059_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp059_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp059_m11 pcp059_m12 pcp059_m22
      pcp059_m11Col pcp059_m12Col pcp059_m22Col
      pcp059_hsI pcp059_hσI pcp059_heI
      42 48 1 48 1 43 1 pcp059_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp059_ev42_s0 :
    OnRect 5170 5184 13020 13095 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 42
        43 1 48 1) :=
  pcp059_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp059_ev42_s0_boxes rfl pcp059_ev42_s0_ok

theorem pcp059_ev44_s0_0 :
    pcp059_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp059_ev44_s0_1 :
    pcp059_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp059_ev44_s0_2 :
    pcp059_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp059_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp059_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp059_m11 pcp059_m12 pcp059_m22
      pcp059_m11Col pcp059_m12Col pcp059_m22Col
      pcp059_hsI pcp059_hσI pcp059_heI
      44 48 1 48 1 45 1 pcp059_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp059_ev44_s0 :
    OnRect 5170 5184 13020 13095 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 44
        45 1 48 1) :=
  pcp059_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp059_ev44_s0_boxes rfl pcp059_ev44_s0_ok

theorem pcp059_ev46_s0_0 :
    pcp059_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp059_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp059_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp059_m11 pcp059_m12 pcp059_m22
      pcp059_m11Col pcp059_m12Col pcp059_m22Col
      pcp059_hsI pcp059_hσI pcp059_heI
      46 48 1 48 1 47 1 pcp059_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp059_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp059_ev46_s0 :
    OnRect 5170 5184 13020 13095 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 46
        47 1 48 1) :=
  pcp059_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp059_ev46_s0_boxes rfl pcp059_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
