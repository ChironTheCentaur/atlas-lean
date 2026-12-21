/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 11 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od12_s0_0 :
    pcp102_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_1 :
    pcp102_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_2 :
    pcp102_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_3 :
    pcp102_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_4 :
    pcp102_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_5 :
    pcp102_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_6 :
    pcp102_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_7 :
    pcp102_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_8 :
    pcp102_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_9 :
    pcp102_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_10 :
    pcp102_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_11 :
    pcp102_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_12 :
    pcp102_odBoxOk 12
      ⟨32, 33, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_13 :
    pcp102_odBoxOk 12
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_14 :
    pcp102_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_15 :
    pcp102_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_16 :
    pcp102_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_17 :
    pcp102_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_18 :
    pcp102_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_19 :
    pcp102_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_20 :
    pcp102_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_21 :
    pcp102_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_22 :
    pcp102_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_23 :
    pcp102_odBoxOk 12
      ⟨43, 45, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_24 :
    pcp102_odBoxOk 12
      ⟨45, 47, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_25 :
    pcp102_odBoxOk 12
      ⟨47, 49, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_26 :
    pcp102_odBoxOk 12
      ⟨49, 51, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_27 :
    pcp102_odBoxOk 12
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_28 :
    pcp102_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_29 :
    pcp102_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_30 :
    pcp102_odBoxOk 12
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_31 :
    pcp102_odBoxOk 12
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_32 :
    pcp102_odBoxOk 12
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_33 :
    pcp102_odBoxOk 12
      ⟨63, 67, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_34 :
    pcp102_odBoxOk 12
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_35 :
    pcp102_odBoxOk 12
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_36 :
    pcp102_odBoxOk 12
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_37 :
    pcp102_odBoxOk 12
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_38 :
    pcp102_odBoxOk 12
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_39 :
    pcp102_odBoxOk 12
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od12_s0_40 :
    pcp102_odBoxOk 12
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 9, 1, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 9, 1, false⟩,
   ⟨55, 56, 4, 35, 7, 1, false⟩, ⟨56, 57, 4, 34, 7, 1, false⟩, ⟨57, 58, 4, 34, 7, 1, false⟩,
   ⟨58, 59, 4, 34, 6, 1, false⟩, ⟨59, 60, 4, 34, 6, 1, false⟩, ⟨60, 61, 4, 33, 6, 1, false⟩,
   ⟨61, 62, 4, 33, 6, 1, false⟩, ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩,
   ⟨32, 33, 2, 32, 9, 1, false⟩, ⟨33, 34, 2, 32, 7, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩,
   ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 45, 2, 27, 7, 1, false⟩,
   ⟨45, 47, 2, 26, 6, 1, false⟩, ⟨47, 49, 2, 25, 5, 1, false⟩, ⟨49, 51, 2, 24, 5, 1, false⟩,
   ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 4, 0, false⟩,
   ⟨63, 67, 2, 17, 7, 1, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 5, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 4, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp102_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 12 48 1 96 2 52 4 pcp102_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od12_s0_40 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od12_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 12
        52 4 96 2) :=
  pcp102_oddSeg 12 52 4 (by decide) 96 2 (by decide)
    pcp102_od12_s0_boxes rfl pcp102_od12_s0_ok

theorem pcp102_od13_s0_0 :
    pcp102_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_1 :
    pcp102_odBoxOk 13
      ⟨57, 58, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_2 :
    pcp102_odBoxOk 13
      ⟨58, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_3 :
    pcp102_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_4 :
    pcp102_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_5 :
    pcp102_odBoxOk 13
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_6 :
    pcp102_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_7 :
    pcp102_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_8 :
    pcp102_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_9 :
    pcp102_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_10 :
    pcp102_odBoxOk 13
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_11 :
    pcp102_odBoxOk 13
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_12 :
    pcp102_odBoxOk 13
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_13 :
    pcp102_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_14 :
    pcp102_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_15 :
    pcp102_odBoxOk 13
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_16 :
    pcp102_odBoxOk 13
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_17 :
    pcp102_odBoxOk 13
      ⟨20, 21, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_18 :
    pcp102_odBoxOk 13
      ⟨21, 22, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_19 :
    pcp102_odBoxOk 13
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_20 :
    pcp102_odBoxOk 13
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_21 :
    pcp102_odBoxOk 13
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_22 :
    pcp102_odBoxOk 13
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_23 :
    pcp102_odBoxOk 13
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_24 :
    pcp102_odBoxOk 13
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_25 :
    pcp102_odBoxOk 13
      ⟨28, 30, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_26 :
    pcp102_odBoxOk 13
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_27 :
    pcp102_odBoxOk 13
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_28 :
    pcp102_odBoxOk 13
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_29 :
    pcp102_odBoxOk 13
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_30 :
    pcp102_odBoxOk 13
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_31 :
    pcp102_odBoxOk 13
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_32 :
    pcp102_odBoxOk 13
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od13_s0_33 :
    pcp102_odBoxOk 13
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 8, 1, true⟩, ⟨57, 58, 4, 34, 7, 1, true⟩, ⟨58, 59, 4, 34, 8, 1, false⟩,
   ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 7, 1, false⟩, ⟨61, 62, 4, 33, 6, 1, false⟩,
   ⟨62, 63, 4, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩,
   ⟨65, 66, 4, 32, 6, 1, false⟩, ⟨33, 34, 2, 32, 8, 1, false⟩, ⟨34, 35, 2, 31, 7, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 0, false⟩, ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨20, 21, 1, 28, 7, 1, false⟩,
   ⟨21, 22, 1, 27, 7, 0, false⟩, ⟨22, 23, 1, 26, 6, 0, false⟩, ⟨23, 24, 1, 25, 5, 0, false⟩,
   ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 4, 0, false⟩, ⟨26, 27, 1, 22, 4, 0, false⟩,
   ⟨27, 28, 1, 21, 4, 0, false⟩, ⟨28, 30, 1, 20, 6, 0, false⟩, ⟨30, 32, 1, 18, 6, 0, false⟩,
   ⟨32, 34, 1, 16, 5, 0, false⟩, ⟨34, 36, 1, 14, 5, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩,
   ⟨38, 40, 1, 10, 4, 0, false⟩, ⟨40, 42, 1, 8, 4, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩,
   ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp102_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 13 48 1 48 1 56 4 pcp102_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od13_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od13_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 13
        56 4 48 1) :=
  pcp102_oddSeg 13 56 4 (by decide) 48 1 (by decide)
    pcp102_od13_s0_boxes rfl pcp102_od13_s0_ok

theorem pcp102_od14_s0_0 :
    pcp102_odBoxOk 14
      ⟨60, 61, 4, 33, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_1 :
    pcp102_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_2 :
    pcp102_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_3 :
    pcp102_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_4 :
    pcp102_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_5 :
    pcp102_odBoxOk 14
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_6 :
    pcp102_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_7 :
    pcp102_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_8 :
    pcp102_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_9 :
    pcp102_odBoxOk 14
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_10 :
    pcp102_odBoxOk 14
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_11 :
    pcp102_odBoxOk 14
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_12 :
    pcp102_odBoxOk 14
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_13 :
    pcp102_odBoxOk 14
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_14 :
    pcp102_odBoxOk 14
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_15 :
    pcp102_odBoxOk 14
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_16 :
    pcp102_odBoxOk 14
      ⟨43, 45, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_17 :
    pcp102_odBoxOk 14
      ⟨45, 47, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_18 :
    pcp102_odBoxOk 14
      ⟨47, 49, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_19 :
    pcp102_odBoxOk 14
      ⟨49, 51, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_20 :
    pcp102_odBoxOk 14
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_21 :
    pcp102_odBoxOk 14
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_22 :
    pcp102_odBoxOk 14
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_23 :
    pcp102_odBoxOk 14
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_24 :
    pcp102_odBoxOk 14
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_25 :
    pcp102_odBoxOk 14
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_26 :
    pcp102_odBoxOk 14
      ⟨63, 67, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_27 :
    pcp102_odBoxOk 14
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_28 :
    pcp102_odBoxOk 14
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_29 :
    pcp102_odBoxOk 14
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_30 :
    pcp102_odBoxOk 14
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_31 :
    pcp102_odBoxOk 14
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_32 :
    pcp102_odBoxOk 14
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od14_s0_33 :
    pcp102_odBoxOk 14
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 8, 1, true⟩, ⟨61, 62, 4, 33, 7, 1, true⟩, ⟨62, 63, 4, 33, 7, 1, false⟩,
   ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 5, 1, false⟩,
   ⟨33, 34, 2, 32, 8, 1, false⟩, ⟨34, 35, 2, 31, 7, 1, false⟩, ⟨35, 36, 2, 31, 6, 1, false⟩,
   ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩, ⟨38, 39, 2, 29, 5, 1, false⟩,
   ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩, ⟨41, 42, 2, 28, 5, 1, false⟩,
   ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 45, 2, 27, 7, 1, false⟩, ⟨45, 47, 2, 26, 6, 1, false⟩,
   ⟨47, 49, 2, 25, 6, 1, false⟩, ⟨49, 51, 2, 24, 5, 1, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 67, 2, 17, 7, 1, false⟩,
   ⟨67, 71, 2, 15, 7, 0, false⟩, ⟨71, 75, 2, 13, 5, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp102_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 14 48 1 96 2 60 4 pcp102_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od14_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od14_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 14
        60 4 96 2) :=
  pcp102_oddSeg 14 60 4 (by decide) 96 2 (by decide)
    pcp102_od14_s0_boxes rfl pcp102_od14_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
