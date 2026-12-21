/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP072Core

/-!
# Parent Even Continuum Chunk 16 for `[517/1000,324/625]x[67/50,27/20]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp072_ev42_s0_0 :
    pcp072_evBoxOk 42
      ⟨86, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev42_s0_1 :
    pcp072_evBoxOk 42
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev42_s0_2 :
    pcp072_evBoxOk 42
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev42_s0_3 :
    pcp072_evBoxOk 42
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev42_s0_4 :
    pcp072_evBoxOk 42
      ⟨186, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev42_s0_5 :
    pcp072_evBoxOk 42
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp072_ev42_s0_boxes : List EvenFastBox :=
  [⟨86, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 93, 2, 2, 2, 1⟩,
   ⟨186, 189, 4, 1, 1, 1⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp072_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp072_m11 pcp072_m12 pcp072_m22
      pcp072_m11Col pcp072_m12Col pcp072_m22Col
      pcp072_hsI pcp072_hσI pcp072_heI
      42 48 1 192 4 86 2 pcp072_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev42_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev42_s0_5 <|
  checkEvenSegFast_nil (by decide)

theorem pcp072_ev42_s0 :
    OnRect 2585 2592 6700 6750 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 42
        86 2 192 4) :=
  pcp072_evenSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp072_ev42_s0_boxes rfl pcp072_ev42_s0_ok

theorem pcp072_ev44_s0_0 :
    pcp072_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev44_s0_1 :
    pcp072_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp072_ev44_s0_2 :
    pcp072_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp072_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp072_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp072_m11 pcp072_m12 pcp072_m22
      pcp072_m11Col pcp072_m12Col pcp072_m22Col
      pcp072_hsI pcp072_hσI pcp072_heI
      44 48 1 48 1 45 1 pcp072_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp072_ev44_s0 :
    OnRect 2585 2592 6700 6750 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 44
        45 1 48 1) :=
  pcp072_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp072_ev44_s0_boxes rfl pcp072_ev44_s0_ok

theorem pcp072_ev46_s0_0 :
    pcp072_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp072_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp072_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp072_m11 pcp072_m12 pcp072_m22
      pcp072_m11Col pcp072_m12Col pcp072_m22Col
      pcp072_hsI pcp072_hσI pcp072_heI
      46 48 1 48 1 47 1 pcp072_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp072_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp072_ev46_s0 :
    OnRect 2585 2592 6700 6750 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 46
        47 1 48 1) :=
  pcp072_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp072_ev46_s0_boxes rfl pcp072_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
