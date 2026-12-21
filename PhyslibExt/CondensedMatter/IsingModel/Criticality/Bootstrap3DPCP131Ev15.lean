/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Even Continuum Chunk 15 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_ev42_s0_0 :
    pcp131_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp131_ev42_s0_1 :
    pcp131_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp131_ev42_s0_2 :
    pcp131_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp131_ev42_s0_3 :
    pcp131_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp131_ev42_s0_4 :
    pcp131_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp131_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩,
   ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp131_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp131_m11 pcp131_m12 pcp131_m22
      pcp131_m11Col pcp131_m12Col pcp131_m22Col
      pcp131_hsI pcp131_hσI pcp131_heI
      42 48 1 48 1 43 1 pcp131_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp131_ev42_s0 :
    OnRect 4096 4102 10920 10935 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 42
        43 1 48 1) :=
  pcp131_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp131_ev42_s0_boxes rfl pcp131_ev42_s0_ok

theorem pcp131_ev44_s0_0 :
    pcp131_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp131_ev44_s0_1 :
    pcp131_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp131_ev44_s0_2 :
    pcp131_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp131_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp131_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp131_m11 pcp131_m12 pcp131_m22
      pcp131_m11Col pcp131_m12Col pcp131_m22Col
      pcp131_hsI pcp131_hσI pcp131_heI
      44 48 1 48 1 45 1 pcp131_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp131_ev44_s0 :
    OnRect 4096 4102 10920 10935 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 44
        45 1 48 1) :=
  pcp131_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp131_ev44_s0_boxes rfl pcp131_ev44_s0_ok

theorem pcp131_ev46_s0_0 :
    pcp131_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp131_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp131_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp131_m11 pcp131_m12 pcp131_m22
      pcp131_m11Col pcp131_m12Col pcp131_m22Col
      pcp131_hsI pcp131_hσI pcp131_heI
      46 48 1 48 1 47 1 pcp131_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp131_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp131_ev46_s0 :
    OnRect 4096 4102 10920 10935 8000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 46
        47 1 48 1) :=
  pcp131_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp131_ev46_s0_boxes rfl pcp131_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
