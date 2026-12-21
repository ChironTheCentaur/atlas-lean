/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Odd Continuum Chunk 11 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_od12_s0_0 :
    pcp131_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_1 :
    pcp131_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_2 :
    pcp131_odBoxOk 12
      ⟨54, 55, 4, 35, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_3 :
    pcp131_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_4 :
    pcp131_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_5 :
    pcp131_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_6 :
    pcp131_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_7 :
    pcp131_odBoxOk 12
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_8 :
    pcp131_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_9 :
    pcp131_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_10 :
    pcp131_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_11 :
    pcp131_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_12 :
    pcp131_odBoxOk 12
      ⟨32, 33, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_13 :
    pcp131_odBoxOk 12
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_14 :
    pcp131_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_15 :
    pcp131_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_16 :
    pcp131_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_17 :
    pcp131_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_18 :
    pcp131_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_19 :
    pcp131_odBoxOk 12
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_20 :
    pcp131_odBoxOk 12
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_21 :
    pcp131_odBoxOk 12
      ⟨41, 43, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_22 :
    pcp131_odBoxOk 12
      ⟨43, 45, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_23 :
    pcp131_odBoxOk 12
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_24 :
    pcp131_odBoxOk 12
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_25 :
    pcp131_odBoxOk 12
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_26 :
    pcp131_odBoxOk 12
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_27 :
    pcp131_odBoxOk 12
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_28 :
    pcp131_odBoxOk 12
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_29 :
    pcp131_odBoxOk 12
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_30 :
    pcp131_odBoxOk 12
      ⟨59, 63, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_31 :
    pcp131_odBoxOk 12
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_32 :
    pcp131_odBoxOk 12
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_33 :
    pcp131_odBoxOk 12
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_34 :
    pcp131_odBoxOk 12
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_35 :
    pcp131_odBoxOk 12
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_36 :
    pcp131_odBoxOk 12
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_37 :
    pcp131_odBoxOk 12
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od12_s0_38 :
    pcp131_odBoxOk 12
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 10, 1, false⟩,
   ⟨55, 56, 4, 35, 7, 1, false⟩, ⟨56, 57, 4, 34, 7, 1, false⟩, ⟨57, 58, 4, 34, 7, 1, false⟩,
   ⟨58, 59, 4, 34, 7, 1, false⟩, ⟨59, 60, 4, 34, 6, 1, false⟩, ⟨60, 61, 4, 33, 6, 1, false⟩,
   ⟨61, 62, 4, 33, 6, 1, false⟩, ⟨62, 63, 4, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩,
   ⟨32, 33, 2, 32, 8, 1, false⟩, ⟨33, 34, 2, 32, 7, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩,
   ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨40, 41, 2, 28, 5, 0, false⟩,
   ⟨41, 43, 2, 28, 7, 1, false⟩, ⟨43, 45, 2, 27, 6, 1, false⟩, ⟨45, 47, 2, 26, 6, 0, false⟩,
   ⟨47, 49, 2, 25, 5, 0, false⟩, ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 4, 0, false⟩,
   ⟨59, 63, 2, 19, 7, 0, false⟩, ⟨63, 67, 2, 17, 6, 0, false⟩, ⟨67, 71, 2, 15, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 5, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 4, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp131_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 12 48 1 96 2 52 4 pcp131_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od12_s0_38 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od12_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 12
        52 4 96 2) :=
  pcp131_oddSeg 12 52 4 (by decide) 96 2 (by decide)
    pcp131_od12_s0_boxes rfl pcp131_od12_s0_ok

theorem pcp131_od13_s0_0 :
    pcp131_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_1 :
    pcp131_odBoxOk 13
      ⟨57, 58, 4, 34, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_2 :
    pcp131_odBoxOk 13
      ⟨58, 59, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_3 :
    pcp131_odBoxOk 13
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_4 :
    pcp131_odBoxOk 13
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_5 :
    pcp131_odBoxOk 13
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_6 :
    pcp131_odBoxOk 13
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_7 :
    pcp131_odBoxOk 13
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_8 :
    pcp131_odBoxOk 13
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_9 :
    pcp131_odBoxOk 13
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_10 :
    pcp131_odBoxOk 13
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_11 :
    pcp131_odBoxOk 13
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_12 :
    pcp131_odBoxOk 13
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_13 :
    pcp131_odBoxOk 13
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_14 :
    pcp131_odBoxOk 13
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_15 :
    pcp131_odBoxOk 13
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_16 :
    pcp131_odBoxOk 13
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_17 :
    pcp131_odBoxOk 13
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_18 :
    pcp131_odBoxOk 13
      ⟨81, 83, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_19 :
    pcp131_odBoxOk 13
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_20 :
    pcp131_odBoxOk 13
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_21 :
    pcp131_odBoxOk 13
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_22 :
    pcp131_odBoxOk 13
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_23 :
    pcp131_odBoxOk 13
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_24 :
    pcp131_odBoxOk 13
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_25 :
    pcp131_odBoxOk 13
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_26 :
    pcp131_odBoxOk 13
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_27 :
    pcp131_odBoxOk 13
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_28 :
    pcp131_odBoxOk 13
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_29 :
    pcp131_odBoxOk 13
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_30 :
    pcp131_odBoxOk 13
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_31 :
    pcp131_odBoxOk 13
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_32 :
    pcp131_odBoxOk 13
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_33 :
    pcp131_odBoxOk 13
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_34 :
    pcp131_odBoxOk 13
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_35 :
    pcp131_odBoxOk 13
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od13_s0_36 :
    pcp131_odBoxOk 13
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 8, 1, true⟩, ⟨57, 58, 4, 34, 8, 1, true⟩, ⟨58, 59, 4, 34, 9, 1, false⟩,
   ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 7, 1, false⟩, ⟨61, 62, 4, 33, 7, 1, false⟩,
   ⟨62, 63, 4, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩,
   ⟨65, 66, 4, 32, 6, 1, false⟩, ⟨66, 67, 4, 32, 5, 1, false⟩, ⟨67, 69, 4, 32, 8, 1, false⟩,
   ⟨69, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 6, 1, false⟩, ⟨73, 75, 4, 30, 6, 0, false⟩,
   ⟨75, 77, 4, 30, 6, 0, false⟩, ⟨77, 79, 4, 29, 5, 0, false⟩, ⟨79, 81, 4, 29, 5, 0, false⟩,
   ⟨81, 83, 4, 28, 4, 0, false⟩, ⟨83, 87, 4, 28, 7, 1, false⟩, ⟨87, 91, 4, 27, 6, 0, false⟩,
   ⟨91, 95, 4, 26, 5, 0, false⟩, ⟨95, 99, 4, 25, 5, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩,
   ⟨103, 107, 4, 23, 4, 0, false⟩, ⟨107, 111, 4, 22, 4, 0, false⟩, ⟨111, 115, 4, 21, 4, 0, false⟩,
   ⟨115, 119, 4, 20, 4, 0, false⟩, ⟨119, 127, 4, 19, 7, 0, false⟩, ⟨127, 135, 4, 17, 6, 0, false⟩,
   ⟨135, 143, 4, 15, 5, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩, ⟨151, 159, 4, 11, 5, 0, false⟩,
   ⟨159, 167, 4, 9, 4, 0, false⟩, ⟨167, 175, 4, 7, 4, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 13 48 1 192 4 56 4 pcp131_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od13_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od13_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 13
        56 4 192 4) :=
  pcp131_oddSeg 13 56 4 (by decide) 192 4 (by decide)
    pcp131_od13_s0_boxes rfl pcp131_od13_s0_ok

theorem pcp131_od14_s0_0 :
    pcp131_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_1 :
    pcp131_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_2 :
    pcp131_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_3 :
    pcp131_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_4 :
    pcp131_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_5 :
    pcp131_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_6 :
    pcp131_odBoxOk 14
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_7 :
    pcp131_odBoxOk 14
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_8 :
    pcp131_odBoxOk 14
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_9 :
    pcp131_odBoxOk 14
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_10 :
    pcp131_odBoxOk 14
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_11 :
    pcp131_odBoxOk 14
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_12 :
    pcp131_odBoxOk 14
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_13 :
    pcp131_odBoxOk 14
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_14 :
    pcp131_odBoxOk 14
      ⟨41, 43, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_15 :
    pcp131_odBoxOk 14
      ⟨43, 45, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_16 :
    pcp131_odBoxOk 14
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_17 :
    pcp131_odBoxOk 14
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_18 :
    pcp131_odBoxOk 14
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_19 :
    pcp131_odBoxOk 14
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_20 :
    pcp131_odBoxOk 14
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_21 :
    pcp131_odBoxOk 14
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_22 :
    pcp131_odBoxOk 14
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_23 :
    pcp131_odBoxOk 14
      ⟨59, 63, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_24 :
    pcp131_odBoxOk 14
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_25 :
    pcp131_odBoxOk 14
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_26 :
    pcp131_odBoxOk 14
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_27 :
    pcp131_odBoxOk 14
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_28 :
    pcp131_odBoxOk 14
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_29 :
    pcp131_odBoxOk 14
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_30 :
    pcp131_odBoxOk 14
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od14_s0_31 :
    pcp131_odBoxOk 14
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 7, 1, true⟩, ⟨61, 62, 4, 33, 7, 1, true⟩, ⟨62, 63, 4, 33, 7, 1, false⟩,
   ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 6, 1, false⟩,
   ⟨33, 34, 2, 32, 8, 1, false⟩, ⟨34, 35, 2, 31, 7, 1, false⟩, ⟨35, 36, 2, 31, 6, 1, false⟩,
   ⟨36, 37, 2, 30, 6, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩, ⟨38, 39, 2, 29, 5, 1, false⟩,
   ⟨39, 40, 2, 29, 7, 0, false⟩, ⟨40, 41, 2, 28, 6, 0, false⟩, ⟨41, 43, 2, 28, 7, 1, false⟩,
   ⟨43, 45, 2, 27, 6, 1, false⟩, ⟨45, 47, 2, 26, 6, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 63, 2, 19, 7, 0, false⟩,
   ⟨63, 67, 2, 17, 6, 0, false⟩, ⟨67, 71, 2, 15, 5, 0, false⟩, ⟨71, 75, 2, 13, 5, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 4, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp131_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 14 48 1 96 2 60 4 pcp131_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od14_s0_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od14_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 14
        60 4 96 2) :=
  pcp131_oddSeg 14 60 4 (by decide) 96 2 (by decide)
    pcp131_od14_s0_boxes rfl pcp131_od14_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
