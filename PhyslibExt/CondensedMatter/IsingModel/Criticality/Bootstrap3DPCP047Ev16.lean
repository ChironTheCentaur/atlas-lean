/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Even Continuum Chunk 16 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_ev40_s0_0 :
    pcp047_evBoxOk 40
      ⟨82, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_1 :
    pcp047_evBoxOk 40
      ⟨83, 84, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_2 :
    pcp047_evBoxOk 40
      ⟨84, 85, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_3 :
    pcp047_evBoxOk 40
      ⟨85, 86, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_4 :
    pcp047_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_5 :
    pcp047_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_6 :
    pcp047_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_7 :
    pcp047_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev40_s0_8 :
    pcp047_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev40_s0_boxes : List EvenFastBox :=
  [⟨82, 83, 2, 4, 3, 1⟩, ⟨83, 84, 2, 4, 3, 1⟩, ⟨84, 85, 2, 3, 3, 1⟩, ⟨85, 86, 2, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp047_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      40 48 1 48 1 82 2 pcp047_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev40_s0_8 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev40_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 40
        82 2 48 1) :=
  pcp047_evenSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp047_ev40_s0_boxes rfl pcp047_ev40_s0_ok

theorem pcp047_ev42_s0_0 :
    pcp047_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev42_s0_1 :
    pcp047_evBoxOk 42
      ⟨87, 88, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev42_s0_2 :
    pcp047_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev42_s0_3 :
    pcp047_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev42_s0_4 :
    pcp047_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev42_s0_5 :
    pcp047_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 88, 2, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩,
   ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp047_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      42 48 1 48 1 86 2 pcp047_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev42_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 42
        86 2 48 1) :=
  pcp047_evenSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp047_ev42_s0_boxes rfl pcp047_ev42_s0_ok

theorem pcp047_ev44_s0_0 :
    pcp047_evBoxOk 44
      ⟨90, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev44_s0_1 :
    pcp047_evBoxOk 44
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev44_s0_2 :
    pcp047_evBoxOk 44
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp047_ev44_s0_3 :
    pcp047_evBoxOk 44
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev44_s0_boxes : List EvenFastBox :=
  [⟨90, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp047_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      44 48 1 192 4 90 2 pcp047_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev44_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev44_s0_3 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev44_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 44
        90 2 192 4) :=
  pcp047_evenSeg 44 90 2 (by decide) 192 4 (by decide)
    pcp047_ev44_s0_boxes rfl pcp047_ev44_s0_ok

theorem pcp047_ev46_s0_0 :
    pcp047_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp047_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp047_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp047_m11 pcp047_m12 pcp047_m22
      pcp047_m11Col pcp047_m12Col pcp047_m22Col
      pcp047_hsI pcp047_hσI pcp047_heI
      46 48 1 48 1 47 1 pcp047_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp047_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp047_ev46_s0 :
    OnRect 10340 10368 27765 27830 20000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 46
        47 1 48 1) :=
  pcp047_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp047_ev46_s0_boxes rfl pcp047_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
