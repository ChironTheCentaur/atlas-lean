/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 12 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od15_s0_0 :
    pcp102_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_1 :
    pcp102_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_2 :
    pcp102_odBoxOk 15
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_3 :
    pcp102_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_4 :
    pcp102_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_5 :
    pcp102_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_6 :
    pcp102_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_7 :
    pcp102_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_8 :
    pcp102_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_9 :
    pcp102_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_10 :
    pcp102_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_11 :
    pcp102_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_12 :
    pcp102_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_13 :
    pcp102_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_14 :
    pcp102_odBoxOk 15
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_15 :
    pcp102_odBoxOk 15
      ⟨43, 45, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_16 :
    pcp102_odBoxOk 15
      ⟨45, 47, 2, 26, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_17 :
    pcp102_odBoxOk 15
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_18 :
    pcp102_odBoxOk 15
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_19 :
    pcp102_odBoxOk 15
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_20 :
    pcp102_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_21 :
    pcp102_odBoxOk 15
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_22 :
    pcp102_odBoxOk 15
      ⟨57, 61, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_23 :
    pcp102_odBoxOk 15
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_24 :
    pcp102_odBoxOk 15
      ⟨65, 69, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_25 :
    pcp102_odBoxOk 15
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_26 :
    pcp102_odBoxOk 15
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_27 :
    pcp102_odBoxOk 15
      ⟨77, 81, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_28 :
    pcp102_odBoxOk 15
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_29 :
    pcp102_odBoxOk 15
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od15_s0_30 :
    pcp102_odBoxOk 15
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 6, 1, true⟩, ⟨65, 66, 4, 32, 6, 1, true⟩, ⟨66, 67, 4, 32, 6, 1, false⟩,
   ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨70, 71, 4, 31, 6, 1, false⟩, ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 8, 1, false⟩,
   ⟨37, 38, 2, 30, 7, 1, false⟩, ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩,
   ⟨40, 41, 2, 28, 6, 1, false⟩, ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 6, 0, false⟩,
   ⟨43, 45, 2, 27, 8, 1, false⟩, ⟨45, 47, 2, 26, 11, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 4, 0, false⟩, ⟨57, 61, 2, 20, 7, 1, false⟩, ⟨61, 65, 2, 18, 6, 0, false⟩,
   ⟨65, 69, 2, 16, 5, 0, false⟩, ⟨69, 73, 2, 14, 5, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩,
   ⟨77, 81, 2, 10, 4, 0, false⟩, ⟨81, 85, 2, 8, 4, 0, false⟩, ⟨85, 89, 2, 6, 4, 0, false⟩,
   ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp102_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 15 48 1 96 2 64 4 pcp102_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od15_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od15_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 15
        64 4 96 2) :=
  pcp102_oddSeg 15 64 4 (by decide) 96 2 (by decide)
    pcp102_od15_s0_boxes rfl pcp102_od15_s0_ok

theorem pcp102_od16_s0_0 :
    pcp102_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_1 :
    pcp102_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_2 :
    pcp102_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_3 :
    pcp102_odBoxOk 16
      ⟨71, 73, 4, 31, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_4 :
    pcp102_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_5 :
    pcp102_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_6 :
    pcp102_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_7 :
    pcp102_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_8 :
    pcp102_odBoxOk 16
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_9 :
    pcp102_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_10 :
    pcp102_odBoxOk 16
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_11 :
    pcp102_odBoxOk 16
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_12 :
    pcp102_odBoxOk 16
      ⟨91, 95, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_13 :
    pcp102_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_14 :
    pcp102_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_15 :
    pcp102_odBoxOk 16
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_16 :
    pcp102_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_17 :
    pcp102_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_18 :
    pcp102_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_19 :
    pcp102_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_20 :
    pcp102_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_21 :
    pcp102_odBoxOk 16
      ⟨127, 135, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_22 :
    pcp102_odBoxOk 16
      ⟨135, 143, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_23 :
    pcp102_odBoxOk 16
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_24 :
    pcp102_odBoxOk 16
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_25 :
    pcp102_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_26 :
    pcp102_odBoxOk 16
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_27 :
    pcp102_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od16_s0_28 :
    pcp102_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 73, 4, 31, 10, 1, false⟩, ⟨73, 75, 4, 30, 7, 1, false⟩, ⟨75, 77, 4, 30, 6, 1, false⟩,
   ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 5, 1, false⟩, ⟨81, 83, 4, 28, 5, 1, false⟩,
   ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 5, 1, false⟩, ⟨87, 91, 4, 27, 7, 1, false⟩,
   ⟨91, 95, 4, 26, 6, 1, false⟩, ⟨95, 99, 4, 25, 6, 1, false⟩, ⟨99, 103, 4, 24, 5, 1, false⟩,
   ⟨103, 107, 4, 23, 6, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩,
   ⟨127, 135, 4, 17, 7, 1, false⟩, ⟨135, 143, 4, 15, 7, 0, false⟩, ⟨143, 151, 4, 13, 6, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp102_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 16 48 1 192 4 68 4 pcp102_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od16_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od16_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 16
        68 4 192 4) :=
  pcp102_oddSeg 16 68 4 (by decide) 192 4 (by decide)
    pcp102_od16_s0_boxes rfl pcp102_od16_s0_ok

theorem pcp102_od17_s0_0 :
    pcp102_odBoxOk 17
      ⟨36, 37, 2, 30, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_1 :
    pcp102_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_2 :
    pcp102_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_3 :
    pcp102_odBoxOk 17
      ⟨38, 39, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_4 :
    pcp102_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_5 :
    pcp102_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_6 :
    pcp102_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_7 :
    pcp102_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_8 :
    pcp102_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_9 :
    pcp102_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_10 :
    pcp102_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_11 :
    pcp102_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_12 :
    pcp102_odBoxOk 17
      ⟨47, 49, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_13 :
    pcp102_odBoxOk 17
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_14 :
    pcp102_odBoxOk 17
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_15 :
    pcp102_odBoxOk 17
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_16 :
    pcp102_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_17 :
    pcp102_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_18 :
    pcp102_odBoxOk 17
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_19 :
    pcp102_odBoxOk 17
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_20 :
    pcp102_odBoxOk 17
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_21 :
    pcp102_odBoxOk 17
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_22 :
    pcp102_odBoxOk 17
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_23 :
    pcp102_odBoxOk 17
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_24 :
    pcp102_odBoxOk 17
      ⟨81, 85, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_25 :
    pcp102_odBoxOk 17
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od17_s0_26 :
    pcp102_odBoxOk 17
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 8, 4, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩, ⟨75, 76, 4, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 8, 1, false⟩, ⟨39, 40, 2, 29, 7, 1, false⟩, ⟨40, 41, 2, 28, 7, 1, false⟩,
   ⟨41, 42, 2, 28, 6, 1, false⟩, ⟨42, 43, 2, 27, 6, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩,
   ⟨44, 45, 2, 26, 6, 1, false⟩, ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 49, 2, 25, 7, 1, false⟩, ⟨49, 51, 2, 24, 7, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 4, 0, false⟩, ⟨61, 65, 2, 18, 7, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩,
   ⟨69, 73, 2, 14, 5, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 4, 0, false⟩, ⟨85, 89, 2, 6, 4, 0, false⟩, ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp102_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 17 48 1 96 2 36 2 pcp102_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od17_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od17_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 17
        36 2 96 2) :=
  pcp102_oddSeg 17 36 2 (by decide) 96 2 (by decide)
    pcp102_od17_s0_boxes rfl pcp102_od17_s0_ok

theorem pcp102_od18_s0_0 :
    pcp102_odBoxOk 18
      ⟨38, 39, 2, 29, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_1 :
    pcp102_odBoxOk 18
      ⟨78, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_2 :
    pcp102_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_3 :
    pcp102_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_4 :
    pcp102_odBoxOk 18
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_5 :
    pcp102_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_6 :
    pcp102_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_7 :
    pcp102_odBoxOk 18
      ⟨89, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_8 :
    pcp102_odBoxOk 18
      ⟨93, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_9 :
    pcp102_odBoxOk 18
      ⟨97, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_10 :
    pcp102_odBoxOk 18
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_11 :
    pcp102_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_12 :
    pcp102_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_13 :
    pcp102_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_14 :
    pcp102_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_15 :
    pcp102_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_16 :
    pcp102_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_17 :
    pcp102_odBoxOk 18
      ⟨129, 137, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_18 :
    pcp102_odBoxOk 18
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_19 :
    pcp102_odBoxOk 18
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_20 :
    pcp102_odBoxOk 18
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_21 :
    pcp102_odBoxOk 18
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_22 :
    pcp102_odBoxOk 18
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_23 :
    pcp102_odBoxOk 18
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od18_s0_24 :
    pcp102_odBoxOk 18
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 9, 4, true⟩, ⟨78, 79, 4, 29, 5, 1, false⟩, ⟨79, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 5, 1, false⟩, ⟨89, 93, 4, 26, 7, 1, false⟩, ⟨93, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 101, 4, 24, 6, 1, false⟩, ⟨101, 105, 4, 23, 7, 0, false⟩, ⟨105, 109, 4, 22, 6, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 137, 4, 16, 7, 1, false⟩,
   ⟨137, 145, 4, 14, 6, 0, false⟩, ⟨145, 153, 4, 12, 5, 0, false⟩, ⟨153, 161, 4, 10, 5, 0, false⟩,
   ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp102_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 18 48 1 384 8 38 2 pcp102_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od18_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od18_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 18
        38 2 384 8) :=
  pcp102_oddSeg 18 38 2 (by decide) 384 8 (by decide)
    pcp102_od18_s0_boxes rfl pcp102_od18_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
