/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Even Continuum Chunk 15 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_ev44_s0_0 :
    pcp094_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev44_s0_1 :
    pcp094_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp094_ev44_s0_2 :
    pcp094_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp094_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp094_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      44 48 1 48 1 45 1 pcp094_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp094_ev44_s0 :
    OnRect 1021 1024 2505 2525 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 44
        45 1 48 1) :=
  pcp094_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp094_ev44_s0_boxes rfl pcp094_ev44_s0_ok

theorem pcp094_ev46_s0_0 :
    pcp094_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp094_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp094_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp094_m11 pcp094_m12 pcp094_m22
      pcp094_m11Col pcp094_m12Col pcp094_m22Col
      pcp094_hsI pcp094_hσI pcp094_heI
      46 48 1 48 1 47 1 pcp094_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp094_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp094_ev46_s0 :
    OnRect 1021 1024 2505 2525 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 46
        47 1 48 1) :=
  pcp094_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp094_ev46_s0_boxes rfl pcp094_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
