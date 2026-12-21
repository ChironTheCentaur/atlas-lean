/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Even Continuum Chunk 15 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_ev44_s0_0 :
    pcp076_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp076_ev44_s0_1 :
    pcp076_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp076_ev44_s0_2 :
    pcp076_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp076_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp076_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp076_m11 pcp076_m12 pcp076_m22
      pcp076_m11Col pcp076_m12Col pcp076_m22Col
      pcp076_hsI pcp076_hσI pcp076_heI
      44 48 1 48 1 45 1 pcp076_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp076_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp076_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp076_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp076_ev44_s0 :
    OnRect 1021 1024 2555 2575 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 44
        45 1 48 1) :=
  pcp076_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp076_ev44_s0_boxes rfl pcp076_ev44_s0_ok

theorem pcp076_ev46_s0_0 :
    pcp076_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp076_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp076_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp076_m11 pcp076_m12 pcp076_m22
      pcp076_m11Col pcp076_m12Col pcp076_m22Col
      pcp076_hsI pcp076_hσI pcp076_heI
      46 48 1 48 1 47 1 pcp076_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp076_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp076_ev46_s0 :
    OnRect 1021 1024 2555 2575 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 46
        47 1 48 1) :=
  pcp076_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp076_ev46_s0_boxes rfl pcp076_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
