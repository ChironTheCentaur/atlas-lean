/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP078Core

/-!
# Parent Even Continuum Chunk 15 for `[1021/2000,64/125]x[103/80,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp078_ev44_s0_0 :
    pcp078_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp078_ev44_s0_1 :
    pcp078_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp078_ev44_s0_2 :
    pcp078_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp078_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp078_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp078_m11 pcp078_m12 pcp078_m22
      pcp078_m11Col pcp078_m12Col pcp078_m22Col
      pcp078_hsI pcp078_hσI pcp078_heI
      44 48 1 48 1 45 1 pcp078_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp078_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp078_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp078_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp078_ev44_s0 :
    OnRect 1021 1024 2575 2595 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 44
        45 1 48 1) :=
  pcp078_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp078_ev44_s0_boxes rfl pcp078_ev44_s0_ok

theorem pcp078_ev46_s0_0 :
    pcp078_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp078_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp078_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp078_m11 pcp078_m12 pcp078_m22
      pcp078_m11Col pcp078_m12Col pcp078_m22Col
      pcp078_hsI pcp078_hσI pcp078_heI
      46 48 1 48 1 47 1 pcp078_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp078_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp078_ev46_s0 :
    OnRect 1021 1024 2575 2595 2000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 46
        47 1 48 1) :=
  pcp078_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp078_ev46_s0_boxes rfl pcp078_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
