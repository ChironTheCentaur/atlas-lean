/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 12 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od15_s0_0 :
    pcp015_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_1 :
    pcp015_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_2 :
    pcp015_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_3 :
    pcp015_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_4 :
    pcp015_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_5 :
    pcp015_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_6 :
    pcp015_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_7 :
    pcp015_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_8 :
    pcp015_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_9 :
    pcp015_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_10 :
    pcp015_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_11 :
    pcp015_odBoxOk 15
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_12 :
    pcp015_odBoxOk 15
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_13 :
    pcp015_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_14 :
    pcp015_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_15 :
    pcp015_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_16 :
    pcp015_odBoxOk 15
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_17 :
    pcp015_odBoxOk 15
      ⟨91, 95, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_18 :
    pcp015_odBoxOk 15
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_19 :
    pcp015_odBoxOk 15
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_20 :
    pcp015_odBoxOk 15
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_21 :
    pcp015_odBoxOk 15
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_22 :
    pcp015_odBoxOk 15
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_23 :
    pcp015_odBoxOk 15
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_24 :
    pcp015_odBoxOk 15
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_25 :
    pcp015_odBoxOk 15
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_26 :
    pcp015_odBoxOk 15
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_27 :
    pcp015_odBoxOk 15
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_28 :
    pcp015_odBoxOk 15
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_29 :
    pcp015_odBoxOk 15
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_30 :
    pcp015_odBoxOk 15
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_31 :
    pcp015_odBoxOk 15
      ⟨147, 155, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_32 :
    pcp015_odBoxOk 15
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_33 :
    pcp015_odBoxOk 15
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_34 :
    pcp015_odBoxOk 15
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_35 :
    pcp015_odBoxOk 15
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od15_s0_36 :
    pcp015_odBoxOk 15
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 7, 1, true⟩, ⟨65, 66, 4, 32, 7, 1, true⟩, ⟨66, 67, 4, 32, 7, 1, false⟩,
   ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨70, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 8, 1, false⟩, ⟨73, 75, 4, 30, 7, 1, false⟩,
   ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 6, 1, false⟩,
   ⟨81, 83, 4, 28, 7, 0, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩, ⟨85, 87, 4, 27, 5, 0, false⟩,
   ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩, ⟨91, 95, 4, 26, 7, 1, false⟩,
   ⟨95, 99, 4, 25, 6, 1, false⟩, ⟨99, 103, 4, 24, 6, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 4, 0, false⟩, ⟨147, 155, 4, 12, 8, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩,
   ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp015_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 15 48 1 384 8 64 4 pcp015_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od15_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od15_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 15
        64 4 384 8) :=
  pcp015_oddSeg 15 64 4 (by decide) 384 8 (by decide)
    pcp015_od15_s0_boxes rfl pcp015_od15_s0_ok

theorem pcp015_od16_s0_0 :
    pcp015_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_1 :
    pcp015_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_2 :
    pcp015_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_3 :
    pcp015_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_4 :
    pcp015_odBoxOk 16
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_5 :
    pcp015_odBoxOk 16
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_6 :
    pcp015_odBoxOk 16
      ⟨75, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_7 :
    pcp015_odBoxOk 16
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_8 :
    pcp015_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_9 :
    pcp015_odBoxOk 16
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_10 :
    pcp015_odBoxOk 16
      ⟨83, 85, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_11 :
    pcp015_odBoxOk 16
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_12 :
    pcp015_odBoxOk 16
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_13 :
    pcp015_odBoxOk 16
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_14 :
    pcp015_odBoxOk 16
      ⟨91, 95, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_15 :
    pcp015_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_16 :
    pcp015_odBoxOk 16
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_17 :
    pcp015_odBoxOk 16
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_18 :
    pcp015_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_19 :
    pcp015_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_20 :
    pcp015_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_21 :
    pcp015_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_22 :
    pcp015_odBoxOk 16
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_23 :
    pcp015_odBoxOk 16
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_24 :
    pcp015_odBoxOk 16
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_25 :
    pcp015_odBoxOk 16
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_26 :
    pcp015_odBoxOk 16
      ⟨139, 147, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_27 :
    pcp015_odBoxOk 16
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_28 :
    pcp015_odBoxOk 16
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_29 :
    pcp015_odBoxOk 16
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_30 :
    pcp015_odBoxOk 16
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_31 :
    pcp015_odBoxOk 16
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od16_s0_32 :
    pcp015_odBoxOk 16
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨72, 73, 4, 30, 6, 1, false⟩, ⟨73, 75, 4, 30, 8, 1, false⟩,
   ⟨75, 77, 4, 30, 7, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 6, 1, false⟩,
   ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 5, 1, false⟩, ⟨85, 87, 4, 27, 7, 0, false⟩,
   ⟨87, 89, 4, 27, 6, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩, ⟨91, 95, 4, 26, 8, 1, false⟩,
   ⟨95, 99, 4, 25, 6, 1, false⟩, ⟨99, 103, 4, 24, 6, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 4, 0, false⟩, ⟨139, 147, 4, 14, 7, 1, false⟩,
   ⟨147, 155, 4, 12, 6, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩,
   ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp015_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 16 48 1 384 8 68 4 pcp015_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od16_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od16_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 16
        68 4 384 8) :=
  pcp015_oddSeg 16 68 4 (by decide) 384 8 (by decide)
    pcp015_od16_s0_boxes rfl pcp015_od16_s0_ok

theorem pcp015_od17_s0_0 :
    pcp015_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_1 :
    pcp015_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_2 :
    pcp015_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_3 :
    pcp015_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_4 :
    pcp015_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_5 :
    pcp015_odBoxOk 17
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_6 :
    pcp015_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_7 :
    pcp015_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_8 :
    pcp015_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_9 :
    pcp015_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_10 :
    pcp015_odBoxOk 17
      ⟨87, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_11 :
    pcp015_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_12 :
    pcp015_odBoxOk 17
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_13 :
    pcp015_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_14 :
    pcp015_odBoxOk 17
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_15 :
    pcp015_odBoxOk 17
      ⟨99, 103, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_16 :
    pcp015_odBoxOk 17
      ⟨103, 107, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_17 :
    pcp015_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_18 :
    pcp015_odBoxOk 17
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_19 :
    pcp015_odBoxOk 17
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_20 :
    pcp015_odBoxOk 17
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_21 :
    pcp015_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_22 :
    pcp015_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_23 :
    pcp015_odBoxOk 17
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_24 :
    pcp015_odBoxOk 17
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_25 :
    pcp015_odBoxOk 17
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_26 :
    pcp015_odBoxOk 17
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_27 :
    pcp015_odBoxOk 17
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_28 :
    pcp015_odBoxOk 17
      ⟨151, 159, 4, 11, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_29 :
    pcp015_odBoxOk 17
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_30 :
    pcp015_odBoxOk 17
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_31 :
    pcp015_odBoxOk 17
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od17_s0_32 :
    pcp015_odBoxOk 17
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp015_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 79, 4, 29, 8, 1, false⟩,
   ⟨79, 81, 4, 29, 7, 1, false⟩, ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 7, 0, false⟩, ⟨89, 91, 4, 26, 6, 0, false⟩,
   ⟨91, 93, 4, 26, 6, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 99, 4, 25, 8, 1, false⟩,
   ⟨99, 103, 4, 24, 7, 1, false⟩, ⟨103, 107, 4, 23, 7, 0, false⟩, ⟨107, 111, 4, 22, 6, 0, false⟩,
   ⟨111, 115, 4, 21, 6, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 10, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩,
   ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp015_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 17 48 1 192 4 72 4 pcp015_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od17_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od17_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 17
        72 4 192 4) :=
  pcp015_oddSeg 17 72 4 (by decide) 192 4 (by decide)
    pcp015_od17_s0_boxes rfl pcp015_od17_s0_ok

theorem pcp015_od18_s0_0 :
    pcp015_odBoxOk 18
      ⟨76, 77, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_1 :
    pcp015_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_2 :
    pcp015_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_3 :
    pcp015_odBoxOk 18
      ⟨79, 81, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_4 :
    pcp015_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_5 :
    pcp015_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_6 :
    pcp015_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_7 :
    pcp015_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_8 :
    pcp015_odBoxOk 18
      ⟨89, 91, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_9 :
    pcp015_odBoxOk 18
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_10 :
    pcp015_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_11 :
    pcp015_odBoxOk 18
      ⟨95, 99, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_12 :
    pcp015_odBoxOk 18
      ⟨99, 103, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_13 :
    pcp015_odBoxOk 18
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_14 :
    pcp015_odBoxOk 18
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_15 :
    pcp015_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_16 :
    pcp015_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_17 :
    pcp015_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_18 :
    pcp015_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_19 :
    pcp015_odBoxOk 18
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_20 :
    pcp015_odBoxOk 18
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_21 :
    pcp015_odBoxOk 18
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_22 :
    pcp015_odBoxOk 18
      ⟨139, 147, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_23 :
    pcp015_odBoxOk 18
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_24 :
    pcp015_odBoxOk 18
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_25 :
    pcp015_odBoxOk 18
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_26 :
    pcp015_odBoxOk 18
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_27 :
    pcp015_odBoxOk 18
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od18_s0_28 :
    pcp015_odBoxOk 18
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 6, 1, true⟩, ⟨77, 78, 4, 29, 6, 1, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 81, 4, 29, 9, 1, false⟩, ⟨81, 83, 4, 28, 7, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 8, 0, false⟩,
   ⟨91, 93, 4, 26, 6, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 99, 4, 25, 7, 1, false⟩,
   ⟨99, 103, 4, 24, 9, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩, ⟨107, 111, 4, 22, 6, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 147, 4, 14, 9, 0, false⟩, ⟨147, 155, 4, 12, 6, 0, false⟩,
   ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp015_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 18 48 1 384 8 76 4 pcp015_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od18_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od18_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 18
        76 4 384 8) :=
  pcp015_oddSeg 18 76 4 (by decide) 384 8 (by decide)
    pcp015_od18_s0_boxes rfl pcp015_od18_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
