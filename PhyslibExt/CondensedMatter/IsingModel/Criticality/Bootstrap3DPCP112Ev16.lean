/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP112Core

/-!
# Parent Even Continuum Chunk 16 for `[517/1000,324/625]x[27/20,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp112_ev42_s0_0 :
    pcp112_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp112_ev42_s0_1 :
    pcp112_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp112_ev42_s0_2 :
    pcp112_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp112_ev42_s0_3 :
    pcp112_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp112_ev42_s0_4 :
    pcp112_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp112_ev42_s0_5 :
    pcp112_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp112_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 0⟩]
theorem pcp112_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp112_m11 pcp112_m12 pcp112_m22
      pcp112_m11Col pcp112_m12Col pcp112_m22Col
      pcp112_hsI pcp112_hσI pcp112_heI
      42 48 1 192 4 86 2 pcp112_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp112_ev42_s0 :
    OnRect 5170 5184 13500 13525 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp112_alpha 48 1 42
        86 2 192 4) :=
  pcp112_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp112_ev42_s0_boxes rfl pcp112_ev42_s0_ok

theorem pcp112_ev44_s0_0 :
    pcp112_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp112_ev44_s0_1 :
    pcp112_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp112_ev44_s0_2 :
    pcp112_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp112_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp112_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp112_m11 pcp112_m12 pcp112_m22
      pcp112_m11Col pcp112_m12Col pcp112_m22Col
      pcp112_hsI pcp112_hσI pcp112_heI
      44 48 1 48 1 45 1 pcp112_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp112_ev44_s0 :
    OnRect 5170 5184 13500 13525 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp112_alpha 48 1 44
        45 1 48 1) :=
  pcp112_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp112_ev44_s0_boxes rfl pcp112_ev44_s0_ok

theorem pcp112_ev46_s0_0 :
    pcp112_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp112_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp112_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp112_m11 pcp112_m12 pcp112_m22
      pcp112_m11Col pcp112_m12Col pcp112_m22Col
      pcp112_hsI pcp112_hσI pcp112_heI
      46 48 1 48 1 47 1 pcp112_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp112_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp112_ev46_s0 :
    OnRect 5170 5184 13500 13525 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp112_alpha 48 1 46
        47 1 48 1) :=
  pcp112_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp112_ev46_s0_boxes rfl pcp112_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
