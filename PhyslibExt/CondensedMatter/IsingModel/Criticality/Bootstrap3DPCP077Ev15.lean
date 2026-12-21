/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP077Core

/-!
# Parent Even Continuum Chunk 15 for `[509/1000,1021/2000]x[513/400,517/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp077_ev44_s0_0 :
    pcp077_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp077_ev44_s0_1 :
    pcp077_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp077_ev44_s0_2 :
    pcp077_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp077_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp077_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp077_m11 pcp077_m12 pcp077_m22
      pcp077_m11Col pcp077_m12Col pcp077_m22Col
      pcp077_hsI pcp077_hσI pcp077_heI
      44 48 1 48 1 45 1 pcp077_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp077_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp077_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp077_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp077_ev44_s0 :
    OnRect 1018 1021 2565 2585 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 44
        45 1 48 1) :=
  pcp077_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp077_ev44_s0_boxes rfl pcp077_ev44_s0_ok

theorem pcp077_ev46_s0_0 :
    pcp077_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp077_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp077_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp077_m11 pcp077_m12 pcp077_m22
      pcp077_m11Col pcp077_m12Col pcp077_m22Col
      pcp077_hsI pcp077_hσI pcp077_heI
      46 48 1 48 1 47 1 pcp077_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp077_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp077_ev46_s0 :
    OnRect 1018 1021 2565 2585 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 46
        47 1 48 1) :=
  pcp077_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp077_ev46_s0_boxes rfl pcp077_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
