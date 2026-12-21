/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP096Core

/-!
# Parent Even Continuum Chunk 15 for `[509/1000,1021/2000]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp096_ev44_s0_0 :
    pcp096_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp096_ev44_s0_1 :
    pcp096_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp096_ev44_s0_2 :
    pcp096_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp096_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp096_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp096_m11 pcp096_m12 pcp096_m22
      pcp096_m11Col pcp096_m12Col pcp096_m22Col
      pcp096_hsI pcp096_hσI pcp096_heI
      44 48 1 48 1 45 1 pcp096_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp096_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp096_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp096_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp096_ev44_s0 :
    OnRect 1018 1021 2615 2635 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 44
        45 1 48 1) :=
  pcp096_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp096_ev44_s0_boxes rfl pcp096_ev44_s0_ok

theorem pcp096_ev46_s0_0 :
    pcp096_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp096_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp096_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp096_m11 pcp096_m12 pcp096_m22
      pcp096_m11Col pcp096_m12Col pcp096_m22Col
      pcp096_hsI pcp096_hσI pcp096_heI
      46 48 1 48 1 47 1 pcp096_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp096_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp096_ev46_s0 :
    OnRect 1018 1021 2615 2635 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp096_alpha 48 1 46
        47 1 48 1) :=
  pcp096_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp096_ev46_s0_boxes rfl pcp096_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
