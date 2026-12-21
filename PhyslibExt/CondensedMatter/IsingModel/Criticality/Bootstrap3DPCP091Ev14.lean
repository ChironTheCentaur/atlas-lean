/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP091Core

/-!
# Parent Even Continuum Chunk 14 for `[517/1000,324/625]x[1281/1000,2571/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp091_ev40_s0_0 :
    pcp091_evBoxOk 40
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp091_ev40_s0_1 :
    pcp091_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev40_s0_2 :
    pcp091_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev40_s0_3 :
    pcp091_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev40_s0_4 :
    pcp091_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev40_s0_5 :
    pcp091_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev40_s0_6 :
    pcp091_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp091_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩, ⟨44, 45, 1, 2, 2, 0⟩,
   ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp091_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp091_m11 pcp091_m12 pcp091_m22
      pcp091_m11Col pcp091_m12Col pcp091_m22Col
      pcp091_hsI pcp091_hσI pcp091_heI
      40 48 1 48 1 41 1 pcp091_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp091_ev40_s0 :
    OnRect 5170 5184 12810 12855 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 40
        41 1 48 1) :=
  pcp091_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp091_ev40_s0_boxes rfl pcp091_ev40_s0_ok

theorem pcp091_ev42_s0_0 :
    pcp091_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp091_ev42_s0_1 :
    pcp091_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev42_s0_2 :
    pcp091_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev42_s0_3 :
    pcp091_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev42_s0_4 :
    pcp091_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp091_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp091_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp091_m11 pcp091_m12 pcp091_m22
      pcp091_m11Col pcp091_m12Col pcp091_m22Col
      pcp091_hsI pcp091_hσI pcp091_heI
      42 48 1 48 1 43 1 pcp091_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp091_ev42_s0 :
    OnRect 5170 5184 12810 12855 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 42
        43 1 48 1) :=
  pcp091_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp091_ev42_s0_boxes rfl pcp091_ev42_s0_ok

theorem pcp091_ev44_s0_0 :
    pcp091_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev44_s0_1 :
    pcp091_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp091_ev44_s0_2 :
    pcp091_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp091_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp091_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp091_m11 pcp091_m12 pcp091_m22
      pcp091_m11Col pcp091_m12Col pcp091_m22Col
      pcp091_hsI pcp091_hσI pcp091_heI
      44 48 1 48 1 45 1 pcp091_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp091_ev44_s0 :
    OnRect 5170 5184 12810 12855 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 44
        45 1 48 1) :=
  pcp091_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp091_ev44_s0_boxes rfl pcp091_ev44_s0_ok

theorem pcp091_ev46_s0_0 :
    pcp091_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp091_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp091_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp091_m11 pcp091_m12 pcp091_m22
      pcp091_m11Col pcp091_m12Col pcp091_m22Col
      pcp091_hsI pcp091_hσI pcp091_heI
      46 48 1 48 1 47 1 pcp091_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp091_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp091_ev46_s0 :
    OnRect 5170 5184 12810 12855 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 46
        47 1 48 1) :=
  pcp091_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp091_ev46_s0_boxes rfl pcp091_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
