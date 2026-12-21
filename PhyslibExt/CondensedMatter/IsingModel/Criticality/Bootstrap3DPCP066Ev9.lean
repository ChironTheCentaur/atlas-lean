/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP066Core

/-!
# Parent Even Continuum Chunk 9 for `[517/1000,324/625]x[123/100,1239/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp066_ev20_s0_0 :
    pcp066_evBoxOk 20
      ⟨42, 43, 2, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_1 :
    pcp066_evBoxOk 20
      ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_2 :
    pcp066_evBoxOk 20
      ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_3 :
    pcp066_evBoxOk 20
      ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_4 :
    pcp066_evBoxOk 20
      ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_5 :
    pcp066_evBoxOk 20
      ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_6 :
    pcp066_evBoxOk 20
      ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_7 :
    pcp066_evBoxOk 20
      ⟨49, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_8 :
    pcp066_evBoxOk 20
      ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_9 :
    pcp066_evBoxOk 20
      ⟨53, 55, 2, 11, 4, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_10 :
    pcp066_evBoxOk 20
      ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_11 :
    pcp066_evBoxOk 20
      ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_12 :
    pcp066_evBoxOk 20
      ⟨59, 61, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_13 :
    pcp066_evBoxOk 20
      ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_14 :
    pcp066_evBoxOk 20
      ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_15 :
    pcp066_evBoxOk 20
      ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_16 :
    pcp066_evBoxOk 20
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_17 :
    pcp066_evBoxOk 20
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_18 :
    pcp066_evBoxOk 20
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_19 :
    pcp066_evBoxOk 20
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_20 :
    pcp066_evBoxOk 20
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_21 :
    pcp066_evBoxOk 20
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_22 :
    pcp066_evBoxOk 20
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_23 :
    pcp066_evBoxOk 20
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_24 :
    pcp066_evBoxOk 20
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_25 :
    pcp066_evBoxOk 20
      ⟨85, 87, 2, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_26 :
    pcp066_evBoxOk 20
      ⟨87, 89, 2, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_27 :
    pcp066_evBoxOk 20
      ⟨89, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev20_s0_28 :
    pcp066_evBoxOk 20
      ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp066_ev20_s0_boxes : List EvenFastBox :=
  [⟨42, 43, 2, 14, 3, 1⟩, ⟨43, 44, 2, 14, 3, 1⟩, ⟨44, 45, 2, 13, 3, 1⟩, ⟨45, 46, 2, 13, 3, 1⟩,
   ⟨46, 47, 2, 13, 3, 1⟩, ⟨47, 48, 2, 13, 3, 1⟩, ⟨48, 49, 2, 12, 3, 1⟩, ⟨49, 51, 2, 12, 4, 1⟩,
   ⟨51, 53, 2, 12, 4, 1⟩, ⟨53, 55, 2, 11, 4, 1⟩, ⟨55, 57, 2, 11, 3, 1⟩, ⟨57, 59, 2, 10, 3, 1⟩,
   ⟨59, 61, 2, 10, 3, 1⟩, ⟨61, 63, 2, 9, 3, 1⟩, ⟨63, 65, 2, 9, 3, 1⟩, ⟨65, 67, 2, 8, 3, 1⟩,
   ⟨67, 69, 2, 8, 3, 1⟩, ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩,
   ⟨75, 77, 2, 6, 3, 1⟩, ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩,
   ⟨83, 85, 2, 4, 3, 1⟩, ⟨85, 87, 2, 3, 2, 1⟩, ⟨87, 89, 2, 3, 2, 1⟩, ⟨89, 93, 2, 2, 2, 1⟩,
   ⟨93, 96, 2, 1, 1, 1⟩]
theorem pcp066_ev20_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp066_m11 pcp066_m12 pcp066_m22
      pcp066_m11Col pcp066_m12Col pcp066_m22Col
      pcp066_hsI pcp066_hσI pcp066_heI
      20 48 1 96 2 42 2 pcp066_ev20_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev20_s0_28 <|
  checkEvenSegFast_nil (by decide)

theorem pcp066_ev20_s0 :
    OnRect 2585 2592 6150 6195 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp066_alpha 48 1 20
        42 2 96 2) :=
  pcp066_evenSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp066_ev20_s0_boxes rfl pcp066_ev20_s0_ok

theorem pcp066_ev22_s0_0 :
    pcp066_evBoxOk 22
      ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_1 :
    pcp066_evBoxOk 22
      ⟨47, 49, 2, 13, 4, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_2 :
    pcp066_evBoxOk 22
      ⟨49, 51, 2, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_3 :
    pcp066_evBoxOk 22
      ⟨51, 53, 2, 12, 4, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_4 :
    pcp066_evBoxOk 22
      ⟨53, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_5 :
    pcp066_evBoxOk 22
      ⟨55, 57, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_6 :
    pcp066_evBoxOk 22
      ⟨57, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_7 :
    pcp066_evBoxOk 22
      ⟨59, 61, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_8 :
    pcp066_evBoxOk 22
      ⟨61, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_9 :
    pcp066_evBoxOk 22
      ⟨63, 65, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_10 :
    pcp066_evBoxOk 22
      ⟨65, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_11 :
    pcp066_evBoxOk 22
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_12 :
    pcp066_evBoxOk 22
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_13 :
    pcp066_evBoxOk 22
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_14 :
    pcp066_evBoxOk 22
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_15 :
    pcp066_evBoxOk 22
      ⟨75, 77, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_16 :
    pcp066_evBoxOk 22
      ⟨77, 79, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_17 :
    pcp066_evBoxOk 22
      ⟨79, 81, 2, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_18 :
    pcp066_evBoxOk 22
      ⟨81, 83, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_19 :
    pcp066_evBoxOk 22
      ⟨83, 85, 2, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_20 :
    pcp066_evBoxOk 22
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_21 :
    pcp066_evBoxOk 22
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_22 :
    pcp066_evBoxOk 22
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_23 :
    pcp066_evBoxOk 22
      ⟨91, 95, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp066_ev22_s0_24 :
    pcp066_evBoxOk 22
      ⟨95, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp066_ev22_s0_boxes : List EvenFastBox :=
  [⟨46, 47, 2, 13, 3, 1⟩, ⟨47, 49, 2, 13, 4, 1⟩, ⟨49, 51, 2, 12, 4, 1⟩, ⟨51, 53, 2, 12, 4, 1⟩,
   ⟨53, 55, 2, 11, 3, 1⟩, ⟨55, 57, 2, 11, 3, 1⟩, ⟨57, 59, 2, 10, 3, 1⟩, ⟨59, 61, 2, 10, 3, 1⟩,
   ⟨61, 63, 2, 9, 3, 1⟩, ⟨63, 65, 2, 9, 3, 1⟩, ⟨65, 67, 2, 8, 3, 1⟩, ⟨67, 69, 2, 8, 3, 1⟩,
   ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 3, 1⟩,
   ⟨77, 79, 2, 5, 3, 1⟩, ⟨79, 81, 2, 5, 3, 1⟩, ⟨81, 83, 2, 4, 3, 1⟩, ⟨83, 85, 2, 4, 3, 1⟩,
   ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩, ⟨91, 95, 2, 2, 2, 1⟩,
   ⟨95, 96, 2, 1, 1, 0⟩]
theorem pcp066_ev22_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp066_m11 pcp066_m12 pcp066_m22
      pcp066_m11Col pcp066_m12Col pcp066_m22Col
      pcp066_hsI pcp066_hσI pcp066_heI
      22 48 1 96 2 46 2 pcp066_ev22_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp066_ev22_s0_24 <|
  checkEvenSegFast_nil (by decide)

theorem pcp066_ev22_s0 :
    OnRect 2585 2592 6150 6195 5000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp066_alpha 48 1 22
        46 2 96 2) :=
  pcp066_evenSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp066_ev22_s0_boxes rfl pcp066_ev22_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
