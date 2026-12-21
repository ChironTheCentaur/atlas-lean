/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Odd Continuum Chunk 12 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_od15_s0_0 :
    pcp131_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_1 :
    pcp131_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_2 :
    pcp131_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_3 :
    pcp131_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_4 :
    pcp131_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_5 :
    pcp131_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_6 :
    pcp131_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_7 :
    pcp131_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_8 :
    pcp131_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_9 :
    pcp131_odBoxOk 15
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_10 :
    pcp131_odBoxOk 15
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_11 :
    pcp131_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_12 :
    pcp131_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_13 :
    pcp131_odBoxOk 15
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_14 :
    pcp131_odBoxOk 15
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_15 :
    pcp131_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_16 :
    pcp131_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_17 :
    pcp131_odBoxOk 15
      ⟨89, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_18 :
    pcp131_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_19 :
    pcp131_odBoxOk 15
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_20 :
    pcp131_odBoxOk 15
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_21 :
    pcp131_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_22 :
    pcp131_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_23 :
    pcp131_odBoxOk 15
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_24 :
    pcp131_odBoxOk 15
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_25 :
    pcp131_odBoxOk 15
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_26 :
    pcp131_odBoxOk 15
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_27 :
    pcp131_odBoxOk 15
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_28 :
    pcp131_odBoxOk 15
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_29 :
    pcp131_odBoxOk 15
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_30 :
    pcp131_odBoxOk 15
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_31 :
    pcp131_odBoxOk 15
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_32 :
    pcp131_odBoxOk 15
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od15_s0_33 :
    pcp131_odBoxOk 15
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 7, 1, true⟩, ⟨65, 66, 4, 32, 6, 1, true⟩, ⟨66, 67, 4, 32, 7, 1, false⟩,
   ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨70, 71, 4, 31, 6, 1, false⟩, ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨72, 73, 4, 30, 6, 1, false⟩,
   ⟨73, 75, 4, 30, 8, 1, false⟩, ⟨75, 77, 4, 30, 7, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 81, 4, 29, 6, 1, false⟩, ⟨81, 83, 4, 28, 6, 0, false⟩, ⟨83, 85, 4, 28, 5, 0, false⟩,
   ⟨85, 87, 4, 27, 5, 0, false⟩, ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 97, 4, 25, 6, 0, false⟩, ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 4, 0, false⟩,
   ⟨117, 121, 4, 19, 4, 0, false⟩, ⟨121, 125, 4, 18, 4, 0, false⟩, ⟨125, 133, 4, 17, 7, 0, false⟩,
   ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 15 48 1 192 4 64 4 pcp131_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od15_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od15_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 15
        64 4 192 4) :=
  pcp131_oddSeg 15 64 4 (by decide) 192 4 (by decide)
    pcp131_od15_s0_boxes rfl pcp131_od15_s0_ok

theorem pcp131_od16_s0_0 :
    pcp131_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_1 :
    pcp131_odBoxOk 16
      ⟨69, 71, 4, 31, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_2 :
    pcp131_odBoxOk 16
      ⟨71, 73, 4, 31, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_3 :
    pcp131_odBoxOk 16
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_4 :
    pcp131_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_5 :
    pcp131_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_6 :
    pcp131_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_7 :
    pcp131_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_8 :
    pcp131_odBoxOk 16
      ⟨83, 87, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_9 :
    pcp131_odBoxOk 16
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_10 :
    pcp131_odBoxOk 16
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_11 :
    pcp131_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_12 :
    pcp131_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_13 :
    pcp131_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_14 :
    pcp131_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_15 :
    pcp131_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_16 :
    pcp131_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_17 :
    pcp131_odBoxOk 16
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_18 :
    pcp131_odBoxOk 16
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_19 :
    pcp131_odBoxOk 16
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_20 :
    pcp131_odBoxOk 16
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_21 :
    pcp131_odBoxOk 16
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_22 :
    pcp131_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_23 :
    pcp131_odBoxOk 16
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_24 :
    pcp131_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od16_s0_25 :
    pcp131_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 71, 4, 31, 10, 4, true⟩, ⟨71, 73, 4, 31, 12, 1, false⟩,
   ⟨73, 75, 4, 30, 7, 1, false⟩, ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 81, 4, 29, 5, 1, false⟩, ⟨81, 83, 4, 28, 6, 0, false⟩, ⟨83, 87, 4, 28, 8, 1, false⟩,
   ⟨87, 91, 4, 27, 6, 1, false⟩, ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩,
   ⟨99, 103, 4, 24, 5, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 127, 4, 19, 7, 0, false⟩,
   ⟨127, 135, 4, 17, 6, 0, false⟩, ⟨135, 143, 4, 15, 5, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 4, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 16 48 1 192 4 68 4 pcp131_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od16_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od16_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 16
        68 4 192 4) :=
  pcp131_oddSeg 16 68 4 (by decide) 192 4 (by decide)
    pcp131_od16_s0_boxes rfl pcp131_od16_s0_ok

theorem pcp131_od17_s0_0 :
    pcp131_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_1 :
    pcp131_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_2 :
    pcp131_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_3 :
    pcp131_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_4 :
    pcp131_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_5 :
    pcp131_odBoxOk 17
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_6 :
    pcp131_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_7 :
    pcp131_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_8 :
    pcp131_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_9 :
    pcp131_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_10 :
    pcp131_odBoxOk 17
      ⟨87, 89, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_11 :
    pcp131_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_12 :
    pcp131_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_13 :
    pcp131_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_14 :
    pcp131_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_15 :
    pcp131_odBoxOk 17
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_16 :
    pcp131_odBoxOk 17
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_17 :
    pcp131_odBoxOk 17
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_18 :
    pcp131_odBoxOk 17
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_19 :
    pcp131_odBoxOk 17
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_20 :
    pcp131_odBoxOk 17
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_21 :
    pcp131_odBoxOk 17
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_22 :
    pcp131_odBoxOk 17
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_23 :
    pcp131_odBoxOk 17
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_24 :
    pcp131_odBoxOk 17
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_25 :
    pcp131_odBoxOk 17
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_26 :
    pcp131_odBoxOk 17
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_27 :
    pcp131_odBoxOk 17
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_28 :
    pcp131_odBoxOk 17
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_29 :
    pcp131_odBoxOk 17
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od17_s0_30 :
    pcp131_odBoxOk 17
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 79, 4, 29, 8, 1, false⟩,
   ⟨79, 81, 4, 29, 7, 1, false⟩, ⟨81, 83, 4, 28, 7, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 8, 0, false⟩, ⟨89, 91, 4, 26, 6, 0, false⟩,
   ⟨91, 93, 4, 26, 5, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 97, 4, 25, 5, 0, false⟩,
   ⟨97, 101, 4, 24, 7, 1, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 6, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 4, 0, false⟩, ⟨125, 129, 4, 17, 4, 0, false⟩, ⟨129, 133, 4, 16, 4, 0, false⟩,
   ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 17 48 1 192 4 72 4 pcp131_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od17_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od17_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 17
        72 4 192 4) :=
  pcp131_oddSeg 17 72 4 (by decide) 192 4 (by decide)
    pcp131_od17_s0_boxes rfl pcp131_od17_s0_ok

theorem pcp131_od18_s0_0 :
    pcp131_odBoxOk 18
      ⟨38, 39, 2, 29, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_1 :
    pcp131_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_2 :
    pcp131_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_3 :
    pcp131_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_4 :
    pcp131_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_5 :
    pcp131_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_6 :
    pcp131_odBoxOk 18
      ⟨87, 91, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_7 :
    pcp131_odBoxOk 18
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_8 :
    pcp131_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_9 :
    pcp131_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_10 :
    pcp131_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_11 :
    pcp131_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_12 :
    pcp131_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_13 :
    pcp131_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_14 :
    pcp131_odBoxOk 18
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_15 :
    pcp131_odBoxOk 18
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_16 :
    pcp131_odBoxOk 18
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_17 :
    pcp131_odBoxOk 18
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_18 :
    pcp131_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_19 :
    pcp131_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_20 :
    pcp131_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_21 :
    pcp131_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od18_s0_22 :
    pcp131_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 10, 4, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩, ⟨85, 87, 4, 27, 6, 0, false⟩,
   ⟨87, 91, 4, 27, 7, 1, false⟩, ⟨91, 95, 4, 26, 7, 0, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩,
   ⟨99, 103, 4, 24, 6, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 127, 4, 19, 7, 0, false⟩,
   ⟨127, 135, 4, 17, 6, 0, false⟩, ⟨135, 143, 4, 15, 6, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 18 48 1 192 4 38 2 pcp131_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od18_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od18_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 18
        38 2 192 4) :=
  pcp131_oddSeg 18 38 2 (by decide) 192 4 (by decide)
    pcp131_od18_s0_boxes rfl pcp131_od18_s0_ok

theorem pcp131_od19_s0_0 :
    pcp131_odBoxOk 19
      ⟨40, 41, 2, 28, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_1 :
    pcp131_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_2 :
    pcp131_odBoxOk 19
      ⟨83, 85, 4, 28, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_3 :
    pcp131_odBoxOk 19
      ⟨85, 87, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_4 :
    pcp131_odBoxOk 19
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_5 :
    pcp131_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_6 :
    pcp131_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_7 :
    pcp131_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_8 :
    pcp131_odBoxOk 19
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_9 :
    pcp131_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_10 :
    pcp131_odBoxOk 19
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_11 :
    pcp131_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_12 :
    pcp131_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_13 :
    pcp131_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_14 :
    pcp131_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_15 :
    pcp131_odBoxOk 19
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_16 :
    pcp131_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_17 :
    pcp131_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_18 :
    pcp131_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_19 :
    pcp131_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_20 :
    pcp131_odBoxOk 19
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_21 :
    pcp131_odBoxOk 19
      ⟨137, 145, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_22 :
    pcp131_odBoxOk 19
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_23 :
    pcp131_odBoxOk 19
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_24 :
    pcp131_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_25 :
    pcp131_odBoxOk 19
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_26 :
    pcp131_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od19_s0_27 :
    pcp131_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 10, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 9, 1, false⟩,
   ⟨85, 87, 4, 27, 7, 1, false⟩, ⟨87, 89, 4, 27, 7, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 7, 0, false⟩,
   ⟨97, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 5, 0, false⟩, ⟨101, 103, 4, 23, 5, 0, false⟩,
   ⟨103, 105, 4, 23, 5, 0, false⟩, ⟨105, 109, 4, 22, 7, 1, false⟩, ⟨109, 113, 4, 21, 6, 0, false⟩,
   ⟨113, 117, 4, 20, 6, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩,
   ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 4, 0, false⟩,
   ⟨137, 145, 4, 14, 8, 0, false⟩, ⟨145, 153, 4, 12, 6, 0, false⟩, ⟨153, 161, 4, 10, 5, 0, false⟩,
   ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 4, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp131_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 19 48 1 384 8 40 2 pcp131_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od19_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od19_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 19
        40 2 384 8) :=
  pcp131_oddSeg 19 40 2 (by decide) 384 8 (by decide)
    pcp131_od19_s0_boxes rfl pcp131_od19_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
