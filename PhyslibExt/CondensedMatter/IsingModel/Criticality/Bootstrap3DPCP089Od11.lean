/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 11 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od14_s0_0 :
    pcp089_odBoxOk 14
      ⟨60, 61, 4, 33, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_1 :
    pcp089_odBoxOk 14
      ⟨61, 63, 4, 33, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_2 :
    pcp089_odBoxOk 14
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_3 :
    pcp089_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_4 :
    pcp089_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_5 :
    pcp089_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_6 :
    pcp089_odBoxOk 14
      ⟨71, 75, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_7 :
    pcp089_odBoxOk 14
      ⟨75, 79, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_8 :
    pcp089_odBoxOk 14
      ⟨79, 83, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_9 :
    pcp089_odBoxOk 14
      ⟨83, 87, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_10 :
    pcp089_odBoxOk 14
      ⟨87, 91, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_11 :
    pcp089_odBoxOk 14
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_12 :
    pcp089_odBoxOk 14
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_13 :
    pcp089_odBoxOk 14
      ⟨99, 107, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_14 :
    pcp089_odBoxOk 14
      ⟨107, 115, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_15 :
    pcp089_odBoxOk 14
      ⟨115, 123, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_16 :
    pcp089_odBoxOk 14
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_17 :
    pcp089_odBoxOk 14
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_18 :
    pcp089_odBoxOk 14
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_19 :
    pcp089_odBoxOk 14
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_20 :
    pcp089_odBoxOk 14
      ⟨155, 171, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_21 :
    pcp089_odBoxOk 14
      ⟨171, 187, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od14_s0_22 :
    pcp089_odBoxOk 14
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 6, 1, true⟩, ⟨61, 63, 4, 33, 8, 4, true⟩, ⟨63, 65, 4, 33, 8, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 1, false⟩, ⟨69, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 75, 4, 31, 8, 1, false⟩, ⟨75, 79, 4, 30, 6, 1, false⟩, ⟨79, 83, 4, 29, 6, 1, false⟩,
   ⟨83, 87, 4, 28, 6, 1, false⟩, ⟨87, 91, 4, 27, 5, 1, false⟩, ⟨91, 95, 4, 26, 6, 0, false⟩,
   ⟨95, 99, 4, 25, 6, 0, false⟩, ⟨99, 107, 4, 24, 7, 1, false⟩, ⟨107, 115, 4, 22, 7, 0, false⟩,
   ⟨115, 123, 4, 20, 6, 0, false⟩, ⟨123, 131, 4, 18, 6, 0, false⟩, ⟨131, 139, 4, 16, 5, 0, false⟩,
   ⟨139, 147, 4, 14, 5, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩, ⟨155, 171, 4, 10, 6, 0, false⟩,
   ⟨171, 187, 4, 6, 5, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp089_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 14 48 1 192 4 60 4 pcp089_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od14_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od14_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 14
        60 4 192 4) :=
  pcp089_oddSeg 14 60 4 (by decide) 192 4 (by decide)
    pcp089_od14_s0_boxes rfl pcp089_od14_s0_ok

theorem pcp089_od15_s0_0 :
    pcp089_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_1 :
    pcp089_odBoxOk 15
      ⟨65, 66, 4, 32, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_2 :
    pcp089_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_3 :
    pcp089_odBoxOk 15
      ⟨67, 69, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_4 :
    pcp089_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_5 :
    pcp089_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_6 :
    pcp089_odBoxOk 15
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_7 :
    pcp089_odBoxOk 15
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_8 :
    pcp089_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_9 :
    pcp089_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_10 :
    pcp089_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_11 :
    pcp089_odBoxOk 15
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_12 :
    pcp089_odBoxOk 15
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_13 :
    pcp089_odBoxOk 15
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_14 :
    pcp089_odBoxOk 15
      ⟨89, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_15 :
    pcp089_odBoxOk 15
      ⟨93, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_16 :
    pcp089_odBoxOk 15
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_17 :
    pcp089_odBoxOk 15
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_18 :
    pcp089_odBoxOk 15
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_19 :
    pcp089_odBoxOk 15
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_20 :
    pcp089_odBoxOk 15
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_21 :
    pcp089_odBoxOk 15
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_22 :
    pcp089_odBoxOk 15
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_23 :
    pcp089_odBoxOk 15
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_24 :
    pcp089_odBoxOk 15
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_25 :
    pcp089_odBoxOk 15
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_26 :
    pcp089_odBoxOk 15
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_27 :
    pcp089_odBoxOk 15
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_28 :
    pcp089_odBoxOk 15
      ⟨145, 153, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_29 :
    pcp089_odBoxOk 15
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_30 :
    pcp089_odBoxOk 15
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_31 :
    pcp089_odBoxOk 15
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_32 :
    pcp089_odBoxOk 15
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od15_s0_33 :
    pcp089_odBoxOk 15
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 6, 1, true⟩, ⟨65, 66, 4, 32, 5, 1, true⟩, ⟨66, 67, 4, 32, 5, 1, false⟩,
   ⟨67, 69, 4, 32, 8, 1, false⟩, ⟨69, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 6, 1, false⟩,
   ⟨73, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 5, 1, false⟩, ⟨77, 79, 4, 29, 5, 1, false⟩,
   ⟨79, 81, 4, 29, 5, 1, false⟩, ⟨81, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩,
   ⟨85, 87, 4, 27, 5, 0, false⟩, ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 97, 4, 25, 6, 1, false⟩, ⟨97, 101, 4, 24, 7, 0, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩,
   ⟨129, 133, 4, 16, 4, 0, false⟩, ⟨133, 137, 4, 15, 4, 0, false⟩, ⟨137, 141, 4, 14, 4, 0, false⟩,
   ⟨141, 145, 4, 13, 4, 0, false⟩, ⟨145, 153, 4, 12, 6, 1, false⟩, ⟨153, 161, 4, 10, 6, 0, false⟩,
   ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp089_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 15 48 1 384 8 64 4 pcp089_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od15_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od15_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 15
        64 4 384 8) :=
  pcp089_oddSeg 15 64 4 (by decide) 384 8 (by decide)
    pcp089_od15_s0_boxes rfl pcp089_od15_s0_ok

theorem pcp089_od16_s0_0 :
    pcp089_odBoxOk 16
      ⟨34, 35, 2, 31, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_1 :
    pcp089_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_2 :
    pcp089_odBoxOk 16
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_3 :
    pcp089_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_4 :
    pcp089_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_5 :
    pcp089_odBoxOk 16
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_6 :
    pcp089_odBoxOk 16
      ⟨81, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_7 :
    pcp089_odBoxOk 16
      ⟨85, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_8 :
    pcp089_odBoxOk 16
      ⟨89, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_9 :
    pcp089_odBoxOk 16
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_10 :
    pcp089_odBoxOk 16
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_11 :
    pcp089_odBoxOk 16
      ⟨101, 109, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_12 :
    pcp089_odBoxOk 16
      ⟨109, 117, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_13 :
    pcp089_odBoxOk 16
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_14 :
    pcp089_odBoxOk 16
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_15 :
    pcp089_odBoxOk 16
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_16 :
    pcp089_odBoxOk 16
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_17 :
    pcp089_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_18 :
    pcp089_odBoxOk 16
      ⟨157, 173, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_19 :
    pcp089_odBoxOk 16
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od16_s0_20 :
    pcp089_odBoxOk 16
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp089_od16_s0_boxes : List OddFastBox :=
  [⟨34, 35, 2, 31, 9, 1, true⟩, ⟨70, 71, 4, 31, 5, 1, false⟩, ⟨71, 73, 4, 31, 6, 1, false⟩,
   ⟨73, 75, 4, 30, 6, 1, false⟩, ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 85, 4, 28, 6, 1, false⟩, ⟨85, 89, 4, 27, 6, 1, false⟩, ⟨89, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 97, 4, 25, 6, 0, false⟩, ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 109, 4, 23, 7, 1, false⟩,
   ⟨109, 117, 4, 21, 7, 0, false⟩, ⟨117, 125, 4, 19, 6, 0, false⟩, ⟨125, 133, 4, 17, 6, 0, false⟩,
   ⟨133, 141, 4, 15, 5, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 173, 4, 9, 6, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp089_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 16 48 1 192 4 34 2 pcp089_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od16_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od16_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 16
        34 2 192 4) :=
  pcp089_oddSeg 16 34 2 (by decide) 192 4 (by decide)
    pcp089_od16_s0_boxes rfl pcp089_od16_s0_ok

theorem pcp089_od17_s0_0 :
    pcp089_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_1 :
    pcp089_odBoxOk 17
      ⟨37, 38, 2, 30, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_2 :
    pcp089_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_3 :
    pcp089_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_4 :
    pcp089_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_5 :
    pcp089_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_6 :
    pcp089_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_7 :
    pcp089_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_8 :
    pcp089_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_9 :
    pcp089_odBoxOk 17
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_10 :
    pcp089_odBoxOk 17
      ⟨47, 49, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_11 :
    pcp089_odBoxOk 17
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_12 :
    pcp089_odBoxOk 17
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_13 :
    pcp089_odBoxOk 17
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_14 :
    pcp089_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_15 :
    pcp089_odBoxOk 17
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_16 :
    pcp089_odBoxOk 17
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_17 :
    pcp089_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_18 :
    pcp089_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_19 :
    pcp089_odBoxOk 17
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_20 :
    pcp089_odBoxOk 17
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_21 :
    pcp089_odBoxOk 17
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_22 :
    pcp089_odBoxOk 17
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_23 :
    pcp089_odBoxOk 17
      ⟨73, 77, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_24 :
    pcp089_odBoxOk 17
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_25 :
    pcp089_odBoxOk 17
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_26 :
    pcp089_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_27 :
    pcp089_odBoxOk 17
      ⟨178, 185, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od17_s0_28 :
    pcp089_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 7, 4, true⟩, ⟨37, 38, 2, 30, 9, 1, false⟩, ⟨38, 39, 2, 29, 6, 1, false⟩,
   ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩, ⟨41, 42, 2, 28, 5, 1, false⟩,
   ⟨42, 43, 2, 27, 7, 0, false⟩, ⟨43, 44, 2, 27, 6, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩,
   ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 6, 1, false⟩, ⟨49, 51, 2, 24, 7, 0, false⟩,
   ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 4, 0, false⟩, ⟨67, 69, 2, 15, 4, 0, false⟩,
   ⟨69, 71, 2, 14, 4, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩, ⟨73, 77, 2, 12, 6, 1, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp089_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 17 48 1 192 4 36 2 pcp089_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od17_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od17_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 17
        36 2 192 4) :=
  pcp089_oddSeg 17 36 2 (by decide) 192 4 (by decide)
    pcp089_od17_s0_boxes rfl pcp089_od17_s0_ok

theorem pcp089_od18_s0_0 :
    pcp089_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_1 :
    pcp089_odBoxOk 18
      ⟨78, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_2 :
    pcp089_odBoxOk 18
      ⟨79, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_3 :
    pcp089_odBoxOk 18
      ⟨81, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_4 :
    pcp089_odBoxOk 18
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_5 :
    pcp089_odBoxOk 18
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_6 :
    pcp089_odBoxOk 18
      ⟨91, 95, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_7 :
    pcp089_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_8 :
    pcp089_odBoxOk 18
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_9 :
    pcp089_odBoxOk 18
      ⟨103, 111, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_10 :
    pcp089_odBoxOk 18
      ⟨111, 119, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_11 :
    pcp089_odBoxOk 18
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_12 :
    pcp089_odBoxOk 18
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_13 :
    pcp089_odBoxOk 18
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_14 :
    pcp089_odBoxOk 18
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_15 :
    pcp089_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_16 :
    pcp089_odBoxOk 18
      ⟨159, 175, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_17 :
    pcp089_odBoxOk 18
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od18_s0_18 :
    pcp089_odBoxOk 18
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp089_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 7, 1, true⟩, ⟨78, 79, 4, 29, 5, 1, false⟩, ⟨79, 81, 4, 29, 6, 1, false⟩,
   ⟨81, 83, 4, 28, 5, 1, false⟩, ⟨83, 87, 4, 28, 7, 1, false⟩, ⟨87, 91, 4, 27, 6, 1, false⟩,
   ⟨91, 95, 4, 26, 6, 1, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩, ⟨99, 103, 4, 24, 6, 0, false⟩,
   ⟨103, 111, 4, 23, 7, 1, false⟩, ⟨111, 119, 4, 21, 7, 0, false⟩, ⟨119, 127, 4, 19, 6, 0, false⟩,
   ⟨127, 135, 4, 17, 6, 0, false⟩, ⟨135, 143, 4, 15, 5, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 175, 4, 9, 7, 0, false⟩, ⟨175, 191, 4, 5, 5, 0, false⟩,
   ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp089_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 18 48 1 192 4 38 2 pcp089_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od18_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od18_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 18
        38 2 192 4) :=
  pcp089_oddSeg 18 38 2 (by decide) 192 4 (by decide)
    pcp089_od18_s0_boxes rfl pcp089_od18_s0_ok

theorem pcp089_od19_s0_0 :
    pcp089_odBoxOk 19
      ⟨40, 41, 2, 28, 6, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_1 :
    pcp089_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_2 :
    pcp089_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_3 :
    pcp089_odBoxOk 19
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_4 :
    pcp089_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_5 :
    pcp089_odBoxOk 19
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_6 :
    pcp089_odBoxOk 19
      ⟨23, 24, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_7 :
    pcp089_odBoxOk 19
      ⟨24, 25, 1, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_8 :
    pcp089_odBoxOk 19
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_9 :
    pcp089_odBoxOk 19
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_10 :
    pcp089_odBoxOk 19
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_11 :
    pcp089_odBoxOk 19
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_12 :
    pcp089_odBoxOk 19
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_13 :
    pcp089_odBoxOk 19
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_14 :
    pcp089_odBoxOk 19
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_15 :
    pcp089_odBoxOk 19
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_16 :
    pcp089_odBoxOk 19
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_17 :
    pcp089_odBoxOk 19
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_18 :
    pcp089_odBoxOk 19
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_19 :
    pcp089_odBoxOk 19
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_20 :
    pcp089_odBoxOk 19
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_21 :
    pcp089_odBoxOk 19
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_22 :
    pcp089_odBoxOk 19
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_23 :
    pcp089_odBoxOk 19
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od19_s0_24 :
    pcp089_odBoxOk 19
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 6, 4, true⟩, ⟨41, 42, 2, 28, 7, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩,
   ⟨43, 44, 2, 27, 5, 1, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩,
   ⟨23, 24, 1, 25, 7, 1, false⟩, ⟨24, 25, 1, 24, 6, 1, false⟩, ⟨25, 26, 1, 23, 7, 0, false⟩,
   ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 4, 0, false⟩, ⟨34, 35, 1, 14, 4, 0, false⟩,
   ⟨35, 36, 1, 13, 4, 0, false⟩, ⟨36, 38, 1, 12, 7, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 19 48 1 48 1 40 2 pcp089_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od19_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od19_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 19
        40 2 48 1) :=
  pcp089_oddSeg 19 40 2 (by decide) 48 1 (by decide)
    pcp089_od19_s0_boxes rfl pcp089_od19_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
