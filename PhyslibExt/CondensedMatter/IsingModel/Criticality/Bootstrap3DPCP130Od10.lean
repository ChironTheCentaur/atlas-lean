/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP130Core

/-!
# Parent Odd Continuum Chunk 10 for `[64/125,4099/8000]x[2063/1600,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp130_od12_s0_0 :
    pcp130_odBoxOk 12
      ⟨52, 53, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_1 :
    pcp130_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_2 :
    pcp130_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_3 :
    pcp130_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_4 :
    pcp130_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_5 :
    pcp130_odBoxOk 12
      ⟨57, 59, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_6 :
    pcp130_odBoxOk 12
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_7 :
    pcp130_odBoxOk 12
      ⟨61, 63, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_8 :
    pcp130_odBoxOk 12
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_9 :
    pcp130_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_10 :
    pcp130_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_11 :
    pcp130_odBoxOk 12
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_12 :
    pcp130_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_13 :
    pcp130_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_14 :
    pcp130_odBoxOk 12
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_15 :
    pcp130_odBoxOk 12
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_16 :
    pcp130_odBoxOk 12
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_17 :
    pcp130_odBoxOk 12
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_18 :
    pcp130_odBoxOk 12
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_19 :
    pcp130_odBoxOk 12
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_20 :
    pcp130_odBoxOk 12
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_21 :
    pcp130_odBoxOk 12
      ⟨101, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_22 :
    pcp130_odBoxOk 12
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_23 :
    pcp130_odBoxOk 12
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_24 :
    pcp130_odBoxOk 12
      ⟨117, 125, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_25 :
    pcp130_odBoxOk 12
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_26 :
    pcp130_odBoxOk 12
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_27 :
    pcp130_odBoxOk 12
      ⟨141, 149, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_28 :
    pcp130_odBoxOk 12
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_29 :
    pcp130_odBoxOk 12
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_30 :
    pcp130_odBoxOk 12
      ⟨165, 181, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od12_s0_31 :
    pcp130_odBoxOk 12
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 7, 1, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 6, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 7, 0, false⟩, ⟨57, 59, 4, 34, 9, 1, false⟩,
   ⟨59, 61, 4, 34, 7, 1, false⟩, ⟨61, 63, 4, 33, 8, 0, false⟩, ⟨63, 65, 4, 33, 7, 0, false⟩,
   ⟨65, 67, 4, 32, 6, 0, false⟩, ⟨67, 69, 4, 32, 6, 0, false⟩, ⟨69, 71, 4, 31, 5, 0, false⟩,
   ⟨71, 73, 4, 31, 5, 0, false⟩, ⟨73, 75, 4, 30, 5, 0, false⟩, ⟨75, 77, 4, 30, 5, 0, false⟩,
   ⟨77, 81, 4, 29, 7, 1, false⟩, ⟨81, 85, 4, 28, 6, 0, false⟩, ⟨85, 89, 4, 27, 5, 0, false⟩,
   ⟨89, 93, 4, 26, 5, 0, false⟩, ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩,
   ⟨101, 105, 4, 23, 4, 0, false⟩, ⟨105, 109, 4, 22, 4, 0, false⟩, ⟨109, 117, 4, 21, 6, 0, false⟩,
   ⟨117, 125, 4, 19, 5, 0, false⟩, ⟨125, 133, 4, 17, 5, 0, false⟩, ⟨133, 141, 4, 15, 5, 0, false⟩,
   ⟨141, 149, 4, 13, 4, 0, false⟩, ⟨149, 157, 4, 11, 4, 0, false⟩, ⟨157, 165, 4, 9, 4, 0, false⟩,
   ⟨165, 181, 4, 7, 6, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp130_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 12 48 1 192 4 52 4 pcp130_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od12_s0_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od12_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 12
        52 4 192 4) :=
  pcp130_oddSeg 12 52 4 (by decide) 192 4 (by decide)
    pcp130_od12_s0_boxes rfl pcp130_od12_s0_ok

theorem pcp130_od13_s0_0 :
    pcp130_odBoxOk 13
      ⟨28, 29, 2, 34, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_1 :
    pcp130_odBoxOk 13
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_2 :
    pcp130_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_3 :
    pcp130_odBoxOk 13
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_4 :
    pcp130_odBoxOk 13
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_5 :
    pcp130_odBoxOk 13
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_6 :
    pcp130_odBoxOk 13
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_7 :
    pcp130_odBoxOk 13
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_8 :
    pcp130_odBoxOk 13
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_9 :
    pcp130_odBoxOk 13
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_10 :
    pcp130_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_11 :
    pcp130_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_12 :
    pcp130_odBoxOk 13
      ⟨39, 41, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_13 :
    pcp130_odBoxOk 13
      ⟨41, 43, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_14 :
    pcp130_odBoxOk 13
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_15 :
    pcp130_odBoxOk 13
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_16 :
    pcp130_odBoxOk 13
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_17 :
    pcp130_odBoxOk 13
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_18 :
    pcp130_odBoxOk 13
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_19 :
    pcp130_odBoxOk 13
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_20 :
    pcp130_odBoxOk 13
      ⟨55, 59, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_21 :
    pcp130_odBoxOk 13
      ⟨59, 63, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_22 :
    pcp130_odBoxOk 13
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_23 :
    pcp130_odBoxOk 13
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_24 :
    pcp130_odBoxOk 13
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_25 :
    pcp130_odBoxOk 13
      ⟨75, 79, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_26 :
    pcp130_odBoxOk 13
      ⟨79, 83, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_27 :
    pcp130_odBoxOk 13
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_28 :
    pcp130_odBoxOk 13
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od13_s0_29 :
    pcp130_odBoxOk 13
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od13_s0_boxes : List OddFastBox :=
  [⟨28, 29, 2, 34, 8, 4, true⟩, ⟨58, 59, 4, 34, 6, 0, false⟩, ⟨59, 60, 4, 34, 6, 0, false⟩,
   ⟨30, 31, 2, 33, 8, 1, false⟩, ⟨31, 32, 2, 33, 7, 1, false⟩, ⟨32, 33, 2, 32, 7, 0, false⟩,
   ⟨33, 34, 2, 32, 6, 0, false⟩, ⟨34, 35, 2, 31, 6, 0, false⟩, ⟨35, 36, 2, 31, 5, 0, false⟩,
   ⟨36, 37, 2, 30, 5, 0, false⟩, ⟨37, 38, 2, 30, 5, 0, false⟩, ⟨38, 39, 2, 29, 5, 0, false⟩,
   ⟨39, 41, 2, 29, 7, 0, false⟩, ⟨41, 43, 2, 28, 6, 0, false⟩, ⟨43, 45, 2, 27, 5, 0, false⟩,
   ⟨45, 47, 2, 26, 5, 0, false⟩, ⟨47, 49, 2, 25, 5, 0, false⟩, ⟨49, 51, 2, 24, 5, 0, false⟩,
   ⟨51, 53, 2, 23, 4, 0, false⟩, ⟨53, 55, 2, 22, 4, 0, false⟩, ⟨55, 59, 2, 21, 7, 0, false⟩,
   ⟨59, 63, 2, 19, 6, 0, false⟩, ⟨63, 67, 2, 17, 5, 0, false⟩, ⟨67, 71, 2, 15, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 5, 0, false⟩, ⟨75, 79, 2, 11, 4, 0, false⟩, ⟨79, 83, 2, 9, 4, 0, false⟩,
   ⟨83, 87, 2, 7, 4, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp130_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 13 48 1 96 2 28 2 pcp130_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od13_s0_29 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od13_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 13
        28 2 96 2) :=
  pcp130_oddSeg 13 28 2 (by decide) 96 2 (by decide)
    pcp130_od13_s0_boxes rfl pcp130_od13_s0_ok

theorem pcp130_od14_s0_0 :
    pcp130_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_1 :
    pcp130_odBoxOk 14
      ⟨61, 63, 4, 33, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_2 :
    pcp130_odBoxOk 14
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_3 :
    pcp130_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_4 :
    pcp130_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_5 :
    pcp130_odBoxOk 14
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_6 :
    pcp130_odBoxOk 14
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_7 :
    pcp130_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_8 :
    pcp130_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_9 :
    pcp130_odBoxOk 14
      ⟨77, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_10 :
    pcp130_odBoxOk 14
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_11 :
    pcp130_odBoxOk 14
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_12 :
    pcp130_odBoxOk 14
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_13 :
    pcp130_odBoxOk 14
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_14 :
    pcp130_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_15 :
    pcp130_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_16 :
    pcp130_odBoxOk 14
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_17 :
    pcp130_odBoxOk 14
      ⟨109, 117, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_18 :
    pcp130_odBoxOk 14
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_19 :
    pcp130_odBoxOk 14
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_20 :
    pcp130_odBoxOk 14
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_21 :
    pcp130_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_22 :
    pcp130_odBoxOk 14
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_23 :
    pcp130_odBoxOk 14
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_24 :
    pcp130_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_25 :
    pcp130_odBoxOk 14
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od14_s0_26 :
    pcp130_odBoxOk 14
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp130_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 7, 0, true⟩, ⟨61, 63, 4, 33, 7, 4, true⟩, ⟨63, 65, 4, 33, 7, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 0, false⟩, ⟨67, 69, 4, 32, 6, 0, false⟩, ⟨69, 71, 4, 31, 5, 0, false⟩,
   ⟨71, 73, 4, 31, 5, 0, false⟩, ⟨73, 75, 4, 30, 5, 0, false⟩, ⟨75, 77, 4, 30, 5, 0, false⟩,
   ⟨77, 81, 4, 29, 8, 0, false⟩, ⟨81, 85, 4, 28, 6, 0, false⟩, ⟨85, 89, 4, 27, 6, 0, false⟩,
   ⟨89, 93, 4, 26, 5, 0, false⟩, ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩,
   ⟨101, 105, 4, 23, 5, 0, false⟩, ⟨105, 109, 4, 22, 4, 0, false⟩, ⟨109, 117, 4, 21, 7, 0, false⟩,
   ⟨117, 125, 4, 19, 6, 0, false⟩, ⟨125, 133, 4, 17, 5, 0, false⟩, ⟨133, 141, 4, 15, 5, 0, false⟩,
   ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 4, 0, false⟩, ⟨157, 165, 4, 9, 4, 0, false⟩,
   ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp130_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 14 48 1 192 4 60 4 pcp130_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od14_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od14_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 14
        60 4 192 4) :=
  pcp130_oddSeg 14 60 4 (by decide) 192 4 (by decide)
    pcp130_od14_s0_boxes rfl pcp130_od14_s0_ok

theorem pcp130_od15_s0_0 :
    pcp130_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_1 :
    pcp130_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_2 :
    pcp130_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_3 :
    pcp130_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_4 :
    pcp130_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_5 :
    pcp130_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_6 :
    pcp130_odBoxOk 15
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_7 :
    pcp130_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_8 :
    pcp130_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_9 :
    pcp130_odBoxOk 15
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_10 :
    pcp130_odBoxOk 15
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_11 :
    pcp130_odBoxOk 15
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_12 :
    pcp130_odBoxOk 15
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_13 :
    pcp130_odBoxOk 15
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_14 :
    pcp130_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_15 :
    pcp130_odBoxOk 15
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_16 :
    pcp130_odBoxOk 15
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_17 :
    pcp130_odBoxOk 15
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_18 :
    pcp130_odBoxOk 15
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_19 :
    pcp130_odBoxOk 15
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_20 :
    pcp130_odBoxOk 15
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_21 :
    pcp130_odBoxOk 15
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_22 :
    pcp130_odBoxOk 15
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_23 :
    pcp130_odBoxOk 15
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_24 :
    pcp130_odBoxOk 15
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od15_s0_25 :
    pcp130_odBoxOk 15
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp130_od15_s0_boxes : List OddFastBox :=
  [⟨32, 33, 2, 32, 7, 3, true⟩, ⟨66, 67, 4, 32, 5, 0, false⟩, ⟨67, 69, 4, 32, 7, 0, false⟩,
   ⟨69, 71, 4, 31, 6, 0, false⟩, ⟨71, 73, 4, 31, 6, 0, false⟩, ⟨73, 75, 4, 30, 6, 0, false⟩,
   ⟨75, 77, 4, 30, 5, 0, false⟩, ⟨77, 79, 4, 29, 5, 0, false⟩, ⟨79, 81, 4, 29, 5, 0, false⟩,
   ⟨81, 85, 4, 28, 8, 1, false⟩, ⟨85, 89, 4, 27, 6, 0, false⟩, ⟨89, 93, 4, 26, 6, 0, false⟩,
   ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 4, 0, false⟩, ⟨109, 113, 4, 21, 4, 0, false⟩, ⟨113, 121, 4, 20, 7, 0, false⟩,
   ⟨121, 129, 4, 18, 6, 0, false⟩, ⟨129, 137, 4, 16, 5, 0, false⟩, ⟨137, 145, 4, 14, 5, 0, false⟩,
   ⟨145, 153, 4, 12, 5, 0, false⟩, ⟨153, 161, 4, 10, 4, 0, false⟩, ⟨161, 169, 4, 8, 4, 0, false⟩,
   ⟨169, 177, 4, 6, 4, 0, false⟩, ⟨177, 192, 4, 4, 4, 0, false⟩]
theorem pcp130_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 15 48 1 192 4 32 2 pcp130_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od15_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od15_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 15
        32 2 192 4) :=
  pcp130_oddSeg 15 32 2 (by decide) 192 4 (by decide)
    pcp130_od15_s0_boxes rfl pcp130_od15_s0_ok

theorem pcp130_od16_s0_0 :
    pcp130_odBoxOk 16
      ⟨34, 35, 2, 31, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_1 :
    pcp130_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_2 :
    pcp130_odBoxOk 16
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_3 :
    pcp130_odBoxOk 16
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_4 :
    pcp130_odBoxOk 16
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_5 :
    pcp130_odBoxOk 16
      ⟨77, 81, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_6 :
    pcp130_odBoxOk 16
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_7 :
    pcp130_odBoxOk 16
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_8 :
    pcp130_odBoxOk 16
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_9 :
    pcp130_odBoxOk 16
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_10 :
    pcp130_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_11 :
    pcp130_odBoxOk 16
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_12 :
    pcp130_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_13 :
    pcp130_odBoxOk 16
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_14 :
    pcp130_odBoxOk 16
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_15 :
    pcp130_odBoxOk 16
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_16 :
    pcp130_odBoxOk 16
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_17 :
    pcp130_odBoxOk 16
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_18 :
    pcp130_odBoxOk 16
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_19 :
    pcp130_odBoxOk 16
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_20 :
    pcp130_odBoxOk 16
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_21 :
    pcp130_odBoxOk 16
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od16_s0_22 :
    pcp130_odBoxOk 16
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp130_od16_s0_boxes : List OddFastBox :=
  [⟨34, 35, 2, 31, 7, 3, true⟩, ⟨70, 71, 4, 31, 5, 0, false⟩, ⟨71, 73, 4, 31, 6, 0, false⟩,
   ⟨73, 75, 4, 30, 5, 0, false⟩, ⟨75, 77, 4, 30, 5, 0, false⟩, ⟨77, 81, 4, 29, 8, 0, false⟩,
   ⟨81, 85, 4, 28, 6, 0, false⟩, ⟨85, 89, 4, 27, 6, 0, false⟩, ⟨89, 93, 4, 26, 5, 0, false⟩,
   ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 4, 0, false⟩, ⟨113, 121, 4, 20, 7, 0, false⟩,
   ⟨121, 129, 4, 18, 6, 0, false⟩, ⟨129, 137, 4, 16, 5, 0, false⟩, ⟨137, 145, 4, 14, 5, 0, false⟩,
   ⟨145, 153, 4, 12, 5, 0, false⟩, ⟨153, 161, 4, 10, 4, 0, false⟩, ⟨161, 169, 4, 8, 4, 0, false⟩,
   ⟨169, 177, 4, 6, 4, 0, false⟩, ⟨177, 192, 4, 4, 4, 0, false⟩]
theorem pcp130_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 16 48 1 192 4 34 2 pcp130_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od16_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od16_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 16
        34 2 192 4) :=
  pcp130_oddSeg 16 34 2 (by decide) 192 4 (by decide)
    pcp130_od16_s0_boxes rfl pcp130_od16_s0_ok

theorem pcp130_od17_s0_0 :
    pcp130_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_1 :
    pcp130_odBoxOk 17
      ⟨37, 38, 2, 30, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_2 :
    pcp130_odBoxOk 17
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_3 :
    pcp130_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_4 :
    pcp130_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_5 :
    pcp130_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_6 :
    pcp130_odBoxOk 17
      ⟨21, 22, 1, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_7 :
    pcp130_odBoxOk 17
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_8 :
    pcp130_odBoxOk 17
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_9 :
    pcp130_odBoxOk 17
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_10 :
    pcp130_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_11 :
    pcp130_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_12 :
    pcp130_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_13 :
    pcp130_odBoxOk 17
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_14 :
    pcp130_odBoxOk 17
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_15 :
    pcp130_odBoxOk 17
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_16 :
    pcp130_odBoxOk 17
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_17 :
    pcp130_odBoxOk 17
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_18 :
    pcp130_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_19 :
    pcp130_odBoxOk 17
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_20 :
    pcp130_odBoxOk 17
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_21 :
    pcp130_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od17_s0_22 :
    pcp130_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 7, 0, true⟩, ⟨37, 38, 2, 30, 10, 0, false⟩, ⟨38, 39, 2, 29, 5, 0, false⟩,
   ⟨39, 40, 2, 29, 5, 0, false⟩, ⟨40, 41, 2, 28, 5, 0, false⟩, ⟨41, 42, 2, 28, 5, 0, false⟩,
   ⟨21, 22, 1, 27, 8, 1, false⟩, ⟨22, 23, 1, 26, 6, 0, false⟩, ⟨23, 24, 1, 25, 6, 0, false⟩,
   ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 4, 0, false⟩, ⟨29, 31, 1, 19, 7, 0, false⟩,
   ⟨31, 33, 1, 17, 6, 0, false⟩, ⟨33, 35, 1, 15, 5, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 4, 0, false⟩, ⟨41, 43, 1, 7, 4, 0, false⟩,
   ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp130_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 17 48 1 48 1 36 2 pcp130_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od17_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od17_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 17
        36 2 48 1) :=
  pcp130_oddSeg 17 36 2 (by decide) 48 1 (by decide)
    pcp130_od17_s0_boxes rfl pcp130_od17_s0_ok

theorem pcp130_od18_s0_0 :
    pcp130_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_1 :
    pcp130_odBoxOk 18
      ⟨39, 40, 2, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_2 :
    pcp130_odBoxOk 18
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_3 :
    pcp130_odBoxOk 18
      ⟨41, 43, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_4 :
    pcp130_odBoxOk 18
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_5 :
    pcp130_odBoxOk 18
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_6 :
    pcp130_odBoxOk 18
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_7 :
    pcp130_odBoxOk 18
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_8 :
    pcp130_odBoxOk 18
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_9 :
    pcp130_odBoxOk 18
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_10 :
    pcp130_odBoxOk 18
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_11 :
    pcp130_odBoxOk 18
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_12 :
    pcp130_odBoxOk 18
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_13 :
    pcp130_odBoxOk 18
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_14 :
    pcp130_odBoxOk 18
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_15 :
    pcp130_odBoxOk 18
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_16 :
    pcp130_odBoxOk 18
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_17 :
    pcp130_odBoxOk 18
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_18 :
    pcp130_odBoxOk 18
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od18_s0_19 :
    pcp130_odBoxOk 18
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp130_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 7, 0, true⟩, ⟨39, 40, 2, 29, 8, 0, false⟩, ⟨40, 41, 2, 28, 5, 0, false⟩,
   ⟨41, 43, 2, 28, 7, 0, false⟩, ⟨43, 45, 2, 27, 6, 0, false⟩, ⟨45, 47, 2, 26, 6, 0, false⟩,
   ⟨47, 49, 2, 25, 5, 0, false⟩, ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 61, 2, 20, 7, 0, false⟩,
   ⟨61, 65, 2, 18, 6, 0, false⟩, ⟨65, 69, 2, 16, 5, 0, false⟩, ⟨69, 73, 2, 14, 5, 0, false⟩,
   ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 4, 0, false⟩,
   ⟨85, 89, 2, 6, 4, 0, false⟩, ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp130_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 18 48 1 96 2 38 2 pcp130_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od18_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od18_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 18
        38 2 96 2) :=
  pcp130_oddSeg 18 38 2 (by decide) 96 2 (by decide)
    pcp130_od18_s0_boxes rfl pcp130_od18_s0_ok

theorem pcp130_od19_s0_0 :
    pcp130_odBoxOk 19
      ⟨40, 41, 2, 28, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_1 :
    pcp130_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_2 :
    pcp130_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_3 :
    pcp130_odBoxOk 19
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_4 :
    pcp130_odBoxOk 19
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_5 :
    pcp130_odBoxOk 19
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_6 :
    pcp130_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_7 :
    pcp130_odBoxOk 19
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_8 :
    pcp130_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_9 :
    pcp130_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_10 :
    pcp130_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_11 :
    pcp130_odBoxOk 19
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_12 :
    pcp130_odBoxOk 19
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_13 :
    pcp130_odBoxOk 19
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_14 :
    pcp130_odBoxOk 19
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_15 :
    pcp130_odBoxOk 19
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_16 :
    pcp130_odBoxOk 19
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_17 :
    pcp130_odBoxOk 19
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_18 :
    pcp130_odBoxOk 19
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od19_s0_19 :
    pcp130_odBoxOk 19
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp130_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 6, 0, true⟩, ⟨41, 42, 2, 28, 7, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩,
   ⟨43, 45, 2, 27, 8, 0, false⟩, ⟨45, 47, 2, 26, 6, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 6, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 4, 0, false⟩,
   ⟨61, 65, 2, 18, 6, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩, ⟨69, 73, 2, 14, 5, 0, false⟩,
   ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 4, 0, false⟩,
   ⟨85, 89, 2, 6, 4, 0, false⟩, ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp130_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 19 48 1 96 2 40 2 pcp130_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od19_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od19_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 19
        40 2 96 2) :=
  pcp130_oddSeg 19 40 2 (by decide) 96 2 (by decide)
    pcp130_od19_s0_boxes rfl pcp130_od19_s0_ok

theorem pcp130_od20_s0_0 :
    pcp130_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_1 :
    pcp130_odBoxOk 20
      ⟨43, 44, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_2 :
    pcp130_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_3 :
    pcp130_odBoxOk 20
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_4 :
    pcp130_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_5 :
    pcp130_odBoxOk 20
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_6 :
    pcp130_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_7 :
    pcp130_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_8 :
    pcp130_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_9 :
    pcp130_odBoxOk 20
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_10 :
    pcp130_odBoxOk 20
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_11 :
    pcp130_odBoxOk 20
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_12 :
    pcp130_odBoxOk 20
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_13 :
    pcp130_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_14 :
    pcp130_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_15 :
    pcp130_odBoxOk 20
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_16 :
    pcp130_odBoxOk 20
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od20_s0_17 :
    pcp130_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp130_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 0, true⟩, ⟨43, 44, 2, 27, 7, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩,
   ⟨45, 47, 2, 26, 6, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩, ⟨49, 51, 2, 24, 5, 0, false⟩,
   ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 61, 2, 20, 7, 0, false⟩, ⟨61, 65, 2, 18, 6, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩,
   ⟨69, 73, 2, 14, 5, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 4, 0, false⟩, ⟨85, 89, 2, 6, 4, 0, false⟩, ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp130_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 20 48 1 96 2 42 2 pcp130_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od20_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od20_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 20
        42 2 96 2) :=
  pcp130_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp130_od20_s0_boxes rfl pcp130_od20_s0_ok

theorem pcp130_od21_s0_0 :
    pcp130_odBoxOk 21
      ⟨44, 45, 2, 26, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_1 :
    pcp130_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_2 :
    pcp130_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_3 :
    pcp130_odBoxOk 21
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_4 :
    pcp130_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_5 :
    pcp130_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_6 :
    pcp130_odBoxOk 21
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_7 :
    pcp130_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_8 :
    pcp130_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_9 :
    pcp130_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_10 :
    pcp130_odBoxOk 21
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_11 :
    pcp130_odBoxOk 21
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_12 :
    pcp130_odBoxOk 21
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_13 :
    pcp130_odBoxOk 21
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_14 :
    pcp130_odBoxOk 21
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_15 :
    pcp130_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_16 :
    pcp130_odBoxOk 21
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_17 :
    pcp130_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od21_s0_18 :
    pcp130_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 6, 0, true⟩, ⟨45, 46, 2, 26, 6, 0, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩,
   ⟨47, 49, 2, 25, 6, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 4, 0, false⟩, ⟨63, 67, 2, 17, 6, 0, false⟩,
   ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 5, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 4, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp130_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 21 48 1 96 2 44 2 pcp130_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od21_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od21_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 21
        44 2 96 2) :=
  pcp130_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp130_od21_s0_boxes rfl pcp130_od21_s0_ok

theorem pcp130_od22_s0_0 :
    pcp130_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_1 :
    pcp130_odBoxOk 22
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_2 :
    pcp130_odBoxOk 22
      ⟨24, 25, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_3 :
    pcp130_odBoxOk 22
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_4 :
    pcp130_odBoxOk 22
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_5 :
    pcp130_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_6 :
    pcp130_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_7 :
    pcp130_odBoxOk 22
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_8 :
    pcp130_odBoxOk 22
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_9 :
    pcp130_odBoxOk 22
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_10 :
    pcp130_odBoxOk 22
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_11 :
    pcp130_odBoxOk 22
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_12 :
    pcp130_odBoxOk 22
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_13 :
    pcp130_odBoxOk 22
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_14 :
    pcp130_odBoxOk 22
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od22_s0_15 :
    pcp130_odBoxOk 22
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 6, 0, true⟩, ⟨47, 48, 2, 25, 6, 0, false⟩, ⟨24, 25, 1, 24, 8, 0, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 31, 1, 19, 7, 0, false⟩, ⟨31, 33, 1, 17, 6, 0, false⟩,
   ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩,
   ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 4, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp130_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 22 48 1 48 1 46 2 pcp130_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od22_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od22_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 22
        46 2 48 1) :=
  pcp130_oddSeg 22 46 2 (by decide) 48 1 (by decide)
    pcp130_od22_s0_boxes rfl pcp130_od22_s0_ok

theorem pcp130_od23_s0_0 :
    pcp130_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_1 :
    pcp130_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_2 :
    pcp130_odBoxOk 23
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_3 :
    pcp130_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_4 :
    pcp130_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_5 :
    pcp130_odBoxOk 23
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_6 :
    pcp130_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_7 :
    pcp130_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_8 :
    pcp130_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_9 :
    pcp130_odBoxOk 23
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_10 :
    pcp130_odBoxOk 23
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_11 :
    pcp130_odBoxOk 23
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_12 :
    pcp130_odBoxOk 23
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_13 :
    pcp130_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_14 :
    pcp130_odBoxOk 23
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_15 :
    pcp130_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od23_s0_16 :
    pcp130_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp130_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 6, 0, true⟩, ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 7, 0, false⟩,
   ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp130_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 23 48 1 48 1 48 2 pcp130_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od23_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od23_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 23
        48 2 48 1) :=
  pcp130_oddSeg 23 48 2 (by decide) 48 1 (by decide)
    pcp130_od23_s0_boxes rfl pcp130_od23_s0_ok

theorem pcp130_od24_s0_0 :
    pcp130_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_1 :
    pcp130_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_2 :
    pcp130_odBoxOk 24
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_3 :
    pcp130_odBoxOk 24
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_4 :
    pcp130_odBoxOk 24
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_5 :
    pcp130_odBoxOk 24
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_6 :
    pcp130_odBoxOk 24
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_7 :
    pcp130_odBoxOk 24
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_8 :
    pcp130_odBoxOk 24
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_9 :
    pcp130_odBoxOk 24
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_10 :
    pcp130_odBoxOk 24
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_11 :
    pcp130_odBoxOk 24
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_12 :
    pcp130_odBoxOk 24
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od24_s0_13 :
    pcp130_odBoxOk 24
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 6, 0, true⟩, ⟨51, 52, 2, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 7, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 31, 1, 19, 7, 0, false⟩,
   ⟨31, 33, 1, 17, 6, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp130_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 24 48 1 48 1 50 2 pcp130_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od24_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od24_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 24
        50 2 48 1) :=
  pcp130_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp130_od24_s0_boxes rfl pcp130_od24_s0_ok

theorem pcp130_od25_s0_0 :
    pcp130_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_1 :
    pcp130_odBoxOk 25
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_2 :
    pcp130_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_3 :
    pcp130_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_4 :
    pcp130_odBoxOk 25
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_5 :
    pcp130_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_6 :
    pcp130_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_7 :
    pcp130_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_8 :
    pcp130_odBoxOk 25
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_9 :
    pcp130_odBoxOk 25
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_10 :
    pcp130_odBoxOk 25
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_11 :
    pcp130_odBoxOk 25
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_12 :
    pcp130_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_13 :
    pcp130_odBoxOk 25
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od25_s0_14 :
    pcp130_odBoxOk 25
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp130_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 6, 0, true⟩, ⟨53, 54, 2, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 7, 0, false⟩,
   ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 35, 1, 15, 7, 0, false⟩,
   ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp130_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 25 48 1 48 1 52 2 pcp130_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od25_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od25_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 25
        52 2 48 1) :=
  pcp130_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp130_od25_s0_boxes rfl pcp130_od25_s0_ok

theorem pcp130_od26_s0_0 :
    pcp130_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_1 :
    pcp130_odBoxOk 26
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_2 :
    pcp130_odBoxOk 26
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_3 :
    pcp130_odBoxOk 26
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_4 :
    pcp130_odBoxOk 26
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_5 :
    pcp130_odBoxOk 26
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_6 :
    pcp130_odBoxOk 26
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_7 :
    pcp130_odBoxOk 26
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_8 :
    pcp130_odBoxOk 26
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_9 :
    pcp130_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_10 :
    pcp130_odBoxOk 26
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_11 :
    pcp130_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp130_od26_s0_12 :
    pcp130_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp130_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 6, 0, true⟩, ⟨55, 56, 2, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 32, 1, 18, 7, 0, false⟩, ⟨32, 34, 1, 16, 6, 0, false⟩,
   ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp130_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp130_pPos pcp130_pNeg pcp130_pPosCol pcp130_pNegCol
      4096 4099 10315 10320 8000 26 48 1 48 1 54 2 pcp130_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp130_od26_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp130_od26_s0 :
    OnRect 4096 4099 10315 10320 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp130_alpha 48 1 26
        54 2 48 1) :=
  pcp130_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp130_od26_s0_boxes rfl pcp130_od26_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
