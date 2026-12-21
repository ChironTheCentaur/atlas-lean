/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP088Core

/-!
# Parent Even Continuum Chunk 15 for `[1027/2000,103/200]x[4311/3200,4329/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp088_ev40_s0_0 :
    pcp088_evBoxOk 40
      ⟨41, 42, 1, 4, 4, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev40_s0_1 :
    pcp088_evBoxOk 40
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev40_s0_2 :
    pcp088_evBoxOk 40
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev40_s0_3 :
    pcp088_evBoxOk 40
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev40_s0_4 :
    pcp088_evBoxOk 40
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev40_s0_5 :
    pcp088_evBoxOk 40
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev40_s0_6 :
    pcp088_evBoxOk 40
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp088_ev40_s0_boxes : List EvenFastBox :=
  [⟨41, 42, 1, 4, 4, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩,
   ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp088_ev40_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp088_m11 pcp088_m12 pcp088_m22
      pcp088_m11Col pcp088_m12Col pcp088_m22Col
      pcp088_hsI pcp088_hσI pcp088_heI
      40 48 1 48 1 41 1 pcp088_ev40_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev40_s0_6 <|
  checkEvenSegFast_nil (by decide)

theorem pcp088_ev40_s0 :
    OnRect 8216 8240 21555 21645 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 40
        41 1 48 1) :=
  pcp088_evenSeg 40 41 1 (by decide) 48 1 (by decide)
    pcp088_ev40_s0_boxes rfl pcp088_ev40_s0_ok

theorem pcp088_ev42_s0_0 :
    pcp088_evBoxOk 42
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev42_s0_1 :
    pcp088_evBoxOk 42
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev42_s0_2 :
    pcp088_evBoxOk 42
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev42_s0_3 :
    pcp088_evBoxOk 42
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev42_s0_4 :
    pcp088_evBoxOk 42
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp088_ev42_s0_boxes : List EvenFastBox :=
  [⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp088_ev42_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp088_m11 pcp088_m12 pcp088_m22
      pcp088_m11Col pcp088_m12Col pcp088_m22Col
      pcp088_hsI pcp088_hσI pcp088_heI
      42 48 1 48 1 43 1 pcp088_ev42_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev42_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev42_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev42_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev42_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev42_s0_4 <|
  checkEvenSegFast_nil (by decide)

theorem pcp088_ev42_s0 :
    OnRect 8216 8240 21555 21645 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 42
        43 1 48 1) :=
  pcp088_evenSeg 42 43 1 (by decide) 48 1 (by decide)
    pcp088_ev42_s0_boxes rfl pcp088_ev42_s0_ok

theorem pcp088_ev44_s0_0 :
    pcp088_evBoxOk 44
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev44_s0_1 :
    pcp088_evBoxOk 44
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp088_ev44_s0_2 :
    pcp088_evBoxOk 44
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp088_ev44_s0_boxes : List EvenFastBox :=
  [⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp088_ev44_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp088_m11 pcp088_m12 pcp088_m22
      pcp088_m11Col pcp088_m12Col pcp088_m22Col
      pcp088_hsI pcp088_hσI pcp088_heI
      44 48 1 48 1 45 1 pcp088_ev44_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev44_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev44_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev44_s0_2 <|
  checkEvenSegFast_nil (by decide)

theorem pcp088_ev44_s0 :
    OnRect 8216 8240 21555 21645 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 44
        45 1 48 1) :=
  pcp088_evenSeg 44 45 1 (by decide) 48 1 (by decide)
    pcp088_ev44_s0_boxes rfl pcp088_ev44_s0_ok

theorem pcp088_ev46_s0_0 :
    pcp088_evBoxOk 46
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp088_ev46_s0_boxes : List EvenFastBox :=
  [⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp088_ev46_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp088_m11 pcp088_m12 pcp088_m22
      pcp088_m11Col pcp088_m12Col pcp088_m22Col
      pcp088_hsI pcp088_hσI pcp088_heI
      46 48 1 48 1 47 1 pcp088_ev46_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp088_ev46_s0_0 <|
  checkEvenSegFast_nil (by decide)

theorem pcp088_ev46_s0 :
    OnRect 8216 8240 21555 21645 16000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp088_alpha 48 1 46
        47 1 48 1) :=
  pcp088_evenSeg 46 47 1 (by decide) 48 1 (by decide)
    pcp088_ev46_s0_boxes rfl pcp088_ev46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
