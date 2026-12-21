/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP071Core

/-!
# Parent Even Continuum Chunk 14 for `[517/1000,324/625]x[2583/2000,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp071_ev38_s0_0 :
    pcp071_evBoxOk 38
      ⟨39, 40, 1, 5, 4, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_1 :
    pcp071_evBoxOk 38
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_2 :
    pcp071_evBoxOk 38
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_3 :
    pcp071_evBoxOk 38
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_4 :
    pcp071_evBoxOk 38
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_5 :
    pcp071_evBoxOk 38
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_6 :
    pcp071_evBoxOk 38
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_7 :
    pcp071_evBoxOk 38
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev38_s0_8 :
    pcp071_evBoxOk 38
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp071_ev38_s0_boxes : List EvenFastBox :=
  [⟨39, 40, 1, 5, 4, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp071_ev38_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp071_m11 pcp071_m12 pcp071_m22
      pcp071_m11Col pcp071_m12Col pcp071_m22Col
      pcp071_hsI pcp071_hσI pcp071_heI
      38 48 1 48 1 39 1 pcp071_ev38_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev38_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp071_ev38_s0 :
    OnRect 5170 5184 12915 12975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 38
        39 1 48 1) :=
  pcp071_evenSeg 38 39 1 (by decide) 48 1 (by decide)
    pcp071_ev38_s0_boxes rfl pcp071_ev38_s0_ok

theorem pcp071_ev40_s0_0 :
    pcp071_evBoxOk 40
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev40_s0_1 :
    pcp071_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev40_s0_2 :
    pcp071_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev40_s0_3 :
    pcp071_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev40_s0_4 :
    pcp071_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev40_s0_5 :
    pcp071_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev40_s0_6 :
    pcp071_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp071_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp071_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp071_m11 pcp071_m12 pcp071_m22
      pcp071_m11Col pcp071_m12Col pcp071_m22Col
      pcp071_hsI pcp071_hσI pcp071_heI
      40 48 1 48 1 41 1 pcp071_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp071_ev40_s0 :
    OnRect 5170 5184 12915 12975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 40
        41 1 48 1) :=
  pcp071_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp071_ev40_s0_boxes rfl pcp071_ev40_s0_ok

theorem pcp071_ev42_s0_0 :
    pcp071_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev42_s0_1 :
    pcp071_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev42_s0_2 :
    pcp071_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev42_s0_3 :
    pcp071_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev42_s0_4 :
    pcp071_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp071_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp071_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp071_m11 pcp071_m12 pcp071_m22
      pcp071_m11Col pcp071_m12Col pcp071_m22Col
      pcp071_hsI pcp071_hσI pcp071_heI
      42 48 1 48 1 43 1 pcp071_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp071_ev42_s0 :
    OnRect 5170 5184 12915 12975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 42
        43 1 48 1) :=
  pcp071_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp071_ev42_s0_boxes rfl pcp071_ev42_s0_ok

theorem pcp071_ev44_s0_0 :
    pcp071_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp071_ev44_s0_1 :
    pcp071_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp071_ev44_s0_2 :
    pcp071_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp071_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp071_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp071_m11 pcp071_m12 pcp071_m22
      pcp071_m11Col pcp071_m12Col pcp071_m22Col
      pcp071_hsI pcp071_hσI pcp071_heI
      44 48 1 48 1 45 1 pcp071_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp071_ev44_s0 :
    OnRect 5170 5184 12915 12975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 44
        45 1 48 1) :=
  pcp071_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp071_ev44_s0_boxes rfl pcp071_ev44_s0_ok

theorem pcp071_ev46_s0_0 :
    pcp071_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp071_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp071_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp071_m11 pcp071_m12 pcp071_m22
      pcp071_m11Col pcp071_m12Col pcp071_m22Col
      pcp071_hsI pcp071_hσI pcp071_heI
      46 48 1 48 1 47 1 pcp071_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp071_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp071_ev46_s0 :
    OnRect 5170 5184 12915 12975 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 46
        47 1 48 1) :=
  pcp071_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp071_ev46_s0_boxes rfl pcp071_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
