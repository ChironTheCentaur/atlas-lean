/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP108Core

/-!
# Parent Odd Continuum Chunk 10 for `[517/1000,324/625]x[1209/1000,243/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp108_od14_s0_0 :
    pcp108_odBoxOk 14
      ⟨30, 31, 2, 33, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_1 :
    pcp108_odBoxOk 14
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_2 :
    pcp108_odBoxOk 14
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_3 :
    pcp108_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_4 :
    pcp108_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_5 :
    pcp108_odBoxOk 14
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_6 :
    pcp108_odBoxOk 14
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_7 :
    pcp108_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_8 :
    pcp108_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_9 :
    pcp108_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_10 :
    pcp108_odBoxOk 14
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_11 :
    pcp108_odBoxOk 14
      ⟨83, 87, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_12 :
    pcp108_odBoxOk 14
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_13 :
    pcp108_odBoxOk 14
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_14 :
    pcp108_odBoxOk 14
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_15 :
    pcp108_odBoxOk 14
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_16 :
    pcp108_odBoxOk 14
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_17 :
    pcp108_odBoxOk 14
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_18 :
    pcp108_odBoxOk 14
      ⟨111, 119, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_19 :
    pcp108_odBoxOk 14
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_20 :
    pcp108_odBoxOk 14
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_21 :
    pcp108_odBoxOk 14
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_22 :
    pcp108_odBoxOk 14
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_23 :
    pcp108_odBoxOk 14
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_24 :
    pcp108_odBoxOk 14
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_25 :
    pcp108_odBoxOk 14
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_26 :
    pcp108_odBoxOk 14
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od14_s0_27 :
    pcp108_odBoxOk 14
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp108_od14_s0_boxes : List OddFastBox :=
  [⟨30, 31, 2, 33, 8, 4, true⟩, ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 65, 4, 33, 7, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 1, false⟩, ⟨69, 71, 4, 31, 5, 1, false⟩,
   ⟨71, 73, 4, 31, 5, 1, false⟩, ⟨73, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 5, 1, false⟩,
   ⟨77, 79, 4, 29, 6, 0, false⟩, ⟨79, 83, 4, 29, 7, 1, false⟩, ⟨83, 87, 4, 28, 6, 1, false⟩,
   ⟨87, 91, 4, 27, 6, 0, false⟩, ⟨91, 95, 4, 26, 5, 0, false⟩, ⟨95, 99, 4, 25, 5, 0, false⟩,
   ⟨99, 103, 4, 24, 5, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 4, 0, false⟩,
   ⟨111, 119, 4, 21, 7, 1, false⟩, ⟨119, 127, 4, 19, 6, 0, false⟩, ⟨127, 135, 4, 17, 5, 0, false⟩,
   ⟨135, 143, 4, 15, 5, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩, ⟨151, 159, 4, 11, 4, 0, false⟩,
   ⟨159, 167, 4, 9, 4, 0, false⟩, ⟨167, 175, 4, 7, 4, 0, false⟩, ⟨175, 191, 4, 5, 5, 0, false⟩,
   ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp108_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 14 48 1 192 4 30 2 pcp108_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od14_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od14_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 14
        30 2 192 4) :=
  pcp108_oddSeg 14 30 2 (by decide) 192 4 (by decide)
    pcp108_od14_s0_boxes rfl pcp108_od14_s0_ok

theorem pcp108_od15_s0_0 :
    pcp108_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_1 :
    pcp108_odBoxOk 15
      ⟨33, 34, 2, 32, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_2 :
    pcp108_odBoxOk 15
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_3 :
    pcp108_odBoxOk 15
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_4 :
    pcp108_odBoxOk 15
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_5 :
    pcp108_odBoxOk 15
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_6 :
    pcp108_odBoxOk 15
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_7 :
    pcp108_odBoxOk 15
      ⟨39, 41, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_8 :
    pcp108_odBoxOk 15
      ⟨41, 43, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_9 :
    pcp108_odBoxOk 15
      ⟨43, 45, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_10 :
    pcp108_odBoxOk 15
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_11 :
    pcp108_odBoxOk 15
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_12 :
    pcp108_odBoxOk 15
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_13 :
    pcp108_odBoxOk 15
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_14 :
    pcp108_odBoxOk 15
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_15 :
    pcp108_odBoxOk 15
      ⟨55, 57, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_16 :
    pcp108_odBoxOk 15
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_17 :
    pcp108_odBoxOk 15
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_18 :
    pcp108_odBoxOk 15
      ⟨61, 65, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_19 :
    pcp108_odBoxOk 15
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_20 :
    pcp108_odBoxOk 15
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_21 :
    pcp108_odBoxOk 15
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_22 :
    pcp108_odBoxOk 15
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_23 :
    pcp108_odBoxOk 15
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_24 :
    pcp108_odBoxOk 15
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_25 :
    pcp108_odBoxOk 15
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od15_s0_26 :
    pcp108_odBoxOk 15
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp108_od15_s0_boxes : List OddFastBox :=
  [⟨32, 33, 2, 32, 7, 4, true⟩, ⟨33, 34, 2, 32, 9, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 0, false⟩, ⟨36, 37, 2, 30, 6, 0, false⟩, ⟨37, 38, 2, 30, 5, 0, false⟩,
   ⟨38, 39, 2, 29, 5, 0, false⟩, ⟨39, 41, 2, 29, 8, 1, false⟩, ⟨41, 43, 2, 28, 6, 1, false⟩,
   ⟨43, 45, 2, 27, 6, 0, false⟩, ⟨45, 47, 2, 26, 6, 0, false⟩, ⟨47, 49, 2, 25, 5, 0, false⟩,
   ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 4, 0, false⟩, ⟨57, 59, 2, 20, 4, 0, false⟩, ⟨59, 61, 2, 19, 4, 0, false⟩,
   ⟨61, 65, 2, 18, 7, 1, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩, ⟨69, 73, 2, 14, 5, 0, false⟩,
   ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 4, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp108_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 15 48 1 192 4 32 2 pcp108_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od15_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od15_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 15
        32 2 192 4) :=
  pcp108_oddSeg 15 32 2 (by decide) 192 4 (by decide)
    pcp108_od15_s0_boxes rfl pcp108_od15_s0_ok

theorem pcp108_od16_s0_0 :
    pcp108_odBoxOk 16
      ⟨34, 35, 2, 31, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_1 :
    pcp108_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_2 :
    pcp108_odBoxOk 16
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_3 :
    pcp108_odBoxOk 16
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_4 :
    pcp108_odBoxOk 16
      ⟨75, 77, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_5 :
    pcp108_odBoxOk 16
      ⟨77, 79, 4, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_6 :
    pcp108_odBoxOk 16
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_7 :
    pcp108_odBoxOk 16
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_8 :
    pcp108_odBoxOk 16
      ⟨85, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_9 :
    pcp108_odBoxOk 16
      ⟨89, 93, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_10 :
    pcp108_odBoxOk 16
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_11 :
    pcp108_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_12 :
    pcp108_odBoxOk 16
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_13 :
    pcp108_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_14 :
    pcp108_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_15 :
    pcp108_odBoxOk 16
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_16 :
    pcp108_odBoxOk 16
      ⟨117, 125, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_17 :
    pcp108_odBoxOk 16
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_18 :
    pcp108_odBoxOk 16
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_19 :
    pcp108_odBoxOk 16
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_20 :
    pcp108_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_21 :
    pcp108_odBoxOk 16
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_22 :
    pcp108_odBoxOk 16
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_23 :
    pcp108_odBoxOk 16
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od16_s0_24 :
    pcp108_odBoxOk 16
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp108_od16_s0_boxes : List OddFastBox :=
  [⟨34, 35, 2, 31, 11, 1, true⟩, ⟨70, 71, 4, 31, 5, 1, false⟩, ⟨71, 73, 4, 31, 6, 1, false⟩,
   ⟨73, 75, 4, 30, 5, 1, false⟩, ⟨75, 77, 4, 30, 5, 1, false⟩, ⟨77, 79, 4, 29, 8, 0, false⟩,
   ⟨79, 81, 4, 29, 6, 0, false⟩, ⟨81, 85, 4, 28, 7, 1, false⟩, ⟨85, 89, 4, 27, 6, 1, false⟩,
   ⟨89, 93, 4, 26, 7, 0, false⟩, ⟨93, 97, 4, 25, 6, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩,
   ⟨101, 105, 4, 23, 5, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩,
   ⟨113, 117, 4, 20, 4, 0, false⟩, ⟨117, 125, 4, 19, 7, 0, false⟩, ⟨125, 133, 4, 17, 6, 0, false⟩,
   ⟨133, 141, 4, 15, 5, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 4, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp108_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 16 48 1 192 4 34 2 pcp108_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od16_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od16_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 16
        34 2 192 4) :=
  pcp108_oddSeg 16 34 2 (by decide) 192 4 (by decide)
    pcp108_od16_s0_boxes rfl pcp108_od16_s0_ok

theorem pcp108_od17_s0_0 :
    pcp108_odBoxOk 17
      ⟨36, 37, 2, 30, 6, 4, true⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_1 :
    pcp108_odBoxOk 17
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_2 :
    pcp108_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_3 :
    pcp108_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_4 :
    pcp108_odBoxOk 17
      ⟨20, 21, 1, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_5 :
    pcp108_odBoxOk 17
      ⟨21, 22, 1, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_6 :
    pcp108_odBoxOk 17
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_7 :
    pcp108_odBoxOk 17
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_8 :
    pcp108_odBoxOk 17
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_9 :
    pcp108_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_10 :
    pcp108_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_11 :
    pcp108_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_12 :
    pcp108_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_13 :
    pcp108_odBoxOk 17
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_14 :
    pcp108_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_15 :
    pcp108_odBoxOk 17
      ⟨31, 33, 1, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_16 :
    pcp108_odBoxOk 17
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_17 :
    pcp108_odBoxOk 17
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_18 :
    pcp108_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_19 :
    pcp108_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_20 :
    pcp108_odBoxOk 17
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_21 :
    pcp108_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od17_s0_22 :
    pcp108_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp108_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 6, 4, true⟩, ⟨37, 38, 2, 30, 6, 1, false⟩, ⟨38, 39, 2, 29, 6, 0, false⟩,
   ⟨39, 40, 2, 29, 5, 0, false⟩, ⟨20, 21, 1, 28, 8, 1, false⟩, ⟨21, 22, 1, 27, 8, 0, false⟩,
   ⟨22, 23, 1, 26, 6, 0, false⟩, ⟨23, 24, 1, 25, 6, 0, false⟩, ⟨24, 25, 1, 24, 5, 0, false⟩,
   ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 4, 0, false⟩, ⟨30, 31, 1, 18, 4, 0, false⟩,
   ⟨31, 33, 1, 17, 8, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 4, 0, false⟩,
   ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp108_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 17 48 1 48 1 36 2 pcp108_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od17_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od17_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 17
        36 2 48 1) :=
  pcp108_oddSeg 17 36 2 (by decide) 48 1 (by decide)
    pcp108_od17_s0_boxes rfl pcp108_od17_s0_ok

theorem pcp108_od18_s0_0 :
    pcp108_odBoxOk 18
      ⟨38, 39, 2, 29, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_1 :
    pcp108_odBoxOk 18
      ⟨39, 40, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_2 :
    pcp108_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_3 :
    pcp108_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_4 :
    pcp108_odBoxOk 18
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_5 :
    pcp108_odBoxOk 18
      ⟨22, 23, 1, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_6 :
    pcp108_odBoxOk 18
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_7 :
    pcp108_odBoxOk 18
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_8 :
    pcp108_odBoxOk 18
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_9 :
    pcp108_odBoxOk 18
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_10 :
    pcp108_odBoxOk 18
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_11 :
    pcp108_odBoxOk 18
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_12 :
    pcp108_odBoxOk 18
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_13 :
    pcp108_odBoxOk 18
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_14 :
    pcp108_odBoxOk 18
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_15 :
    pcp108_odBoxOk 18
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_16 :
    pcp108_odBoxOk 18
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_17 :
    pcp108_odBoxOk 18
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_18 :
    pcp108_odBoxOk 18
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_19 :
    pcp108_odBoxOk 18
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_20 :
    pcp108_odBoxOk 18
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od18_s0_21 :
    pcp108_odBoxOk 18
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp108_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 9, 0, true⟩, ⟨39, 40, 2, 29, 8, 1, false⟩, ⟨40, 41, 2, 28, 6, 0, false⟩,
   ⟨41, 42, 2, 28, 6, 0, false⟩, ⟨21, 22, 1, 27, 7, 1, false⟩, ⟨22, 23, 1, 26, 6, 1, false⟩,
   ⟨23, 24, 1, 25, 7, 0, false⟩, ⟨24, 25, 1, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 32, 1, 18, 7, 0, false⟩, ⟨32, 34, 1, 16, 6, 0, false⟩,
   ⟨34, 36, 1, 14, 5, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 4, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp108_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 18 48 1 48 1 38 2 pcp108_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od18_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od18_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 18
        38 2 48 1) :=
  pcp108_oddSeg 18 38 2 (by decide) 48 1 (by decide)
    pcp108_od18_s0_boxes rfl pcp108_od18_s0_ok

theorem pcp108_od19_s0_0 :
    pcp108_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_1 :
    pcp108_odBoxOk 19
      ⟨41, 42, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_2 :
    pcp108_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_3 :
    pcp108_odBoxOk 19
      ⟨43, 45, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_4 :
    pcp108_odBoxOk 19
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_5 :
    pcp108_odBoxOk 19
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_6 :
    pcp108_odBoxOk 19
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_7 :
    pcp108_odBoxOk 19
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_8 :
    pcp108_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_9 :
    pcp108_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_10 :
    pcp108_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_11 :
    pcp108_odBoxOk 19
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_12 :
    pcp108_odBoxOk 19
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_13 :
    pcp108_odBoxOk 19
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_14 :
    pcp108_odBoxOk 19
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_15 :
    pcp108_odBoxOk 19
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_16 :
    pcp108_odBoxOk 19
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_17 :
    pcp108_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_18 :
    pcp108_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_19 :
    pcp108_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od19_s0_20 :
    pcp108_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp108_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 7, 3, true⟩, ⟨41, 42, 2, 28, 7, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩,
   ⟨43, 45, 2, 27, 9, 0, false⟩, ⟨45, 47, 2, 26, 6, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 4, 0, false⟩,
   ⟨61, 63, 2, 18, 4, 0, false⟩, ⟨63, 67, 2, 17, 7, 0, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩,
   ⟨71, 75, 2, 13, 5, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp108_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 19 48 1 96 2 40 2 pcp108_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od19_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od19_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 19
        40 2 96 2) :=
  pcp108_oddSeg 19 40 2 (by decide) 96 2 (by decide)
    pcp108_od19_s0_boxes rfl pcp108_od19_s0_ok

theorem pcp108_od20_s0_0 :
    pcp108_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_1 :
    pcp108_odBoxOk 20
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_2 :
    pcp108_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_3 :
    pcp108_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_4 :
    pcp108_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_5 :
    pcp108_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_6 :
    pcp108_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_7 :
    pcp108_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_8 :
    pcp108_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_9 :
    pcp108_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_10 :
    pcp108_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_11 :
    pcp108_odBoxOk 20
      ⟨61, 65, 2, 18, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_12 :
    pcp108_odBoxOk 20
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_13 :
    pcp108_odBoxOk 20
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_14 :
    pcp108_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_15 :
    pcp108_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_16 :
    pcp108_odBoxOk 20
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_17 :
    pcp108_odBoxOk 20
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od20_s0_18 :
    pcp108_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp108_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 0, true⟩, ⟨43, 44, 2, 27, 6, 1, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩,
   ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 7, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩,
   ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 65, 2, 18, 9, 0, false⟩,
   ⟨65, 69, 2, 16, 6, 0, false⟩, ⟨69, 73, 2, 14, 5, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩,
   ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 4, 0, false⟩,
   ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp108_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 20 48 1 96 2 42 2 pcp108_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od20_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od20_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 20
        42 2 96 2) :=
  pcp108_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp108_od20_s0_boxes rfl pcp108_od20_s0_ok

theorem pcp108_od21_s0_0 :
    pcp108_odBoxOk 21
      ⟨44, 45, 2, 26, 6, 3, true⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_1 :
    pcp108_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_2 :
    pcp108_odBoxOk 21
      ⟨23, 24, 1, 25, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_3 :
    pcp108_odBoxOk 21
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_4 :
    pcp108_odBoxOk 21
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_5 :
    pcp108_odBoxOk 21
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_6 :
    pcp108_odBoxOk 21
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_7 :
    pcp108_odBoxOk 21
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_8 :
    pcp108_odBoxOk 21
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_9 :
    pcp108_odBoxOk 21
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_10 :
    pcp108_odBoxOk 21
      ⟨31, 33, 1, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_11 :
    pcp108_odBoxOk 21
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_12 :
    pcp108_odBoxOk 21
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_13 :
    pcp108_odBoxOk 21
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_14 :
    pcp108_odBoxOk 21
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_15 :
    pcp108_odBoxOk 21
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_16 :
    pcp108_odBoxOk 21
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od21_s0_17 :
    pcp108_odBoxOk 21
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp108_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 6, 3, true⟩, ⟨45, 46, 2, 26, 6, 0, false⟩, ⟨23, 24, 1, 25, 9, 0, false⟩,
   ⟨24, 25, 1, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 33, 1, 17, 8, 1, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩,
   ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp108_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 21 48 1 48 1 44 2 pcp108_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od21_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od21_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 21
        44 2 48 1) :=
  pcp108_oddSeg 21 44 2 (by decide) 48 1 (by decide)
    pcp108_od21_s0_boxes rfl pcp108_od21_s0_ok

theorem pcp108_od22_s0_0 :
    pcp108_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_1 :
    pcp108_odBoxOk 22
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_2 :
    pcp108_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_3 :
    pcp108_odBoxOk 22
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_4 :
    pcp108_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_5 :
    pcp108_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_6 :
    pcp108_odBoxOk 22
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_7 :
    pcp108_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_8 :
    pcp108_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_9 :
    pcp108_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_10 :
    pcp108_odBoxOk 22
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_11 :
    pcp108_odBoxOk 22
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_12 :
    pcp108_odBoxOk 22
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_13 :
    pcp108_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_14 :
    pcp108_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_15 :
    pcp108_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_16 :
    pcp108_odBoxOk 22
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od22_s0_17 :
    pcp108_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp108_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 6, 0, true⟩, ⟨47, 48, 2, 25, 6, 1, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩,
   ⟨49, 51, 2, 24, 7, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 67, 2, 17, 7, 0, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩,
   ⟨71, 75, 2, 13, 6, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp108_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 22 48 1 96 2 46 2 pcp108_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od22_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od22_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 22
        46 2 96 2) :=
  pcp108_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp108_od22_s0_boxes rfl pcp108_od22_s0_ok

theorem pcp108_od23_s0_0 :
    pcp108_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_1 :
    pcp108_odBoxOk 23
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_2 :
    pcp108_odBoxOk 23
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_3 :
    pcp108_odBoxOk 23
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_4 :
    pcp108_odBoxOk 23
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_5 :
    pcp108_odBoxOk 23
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_6 :
    pcp108_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_7 :
    pcp108_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_8 :
    pcp108_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_9 :
    pcp108_odBoxOk 23
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_10 :
    pcp108_odBoxOk 23
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_11 :
    pcp108_odBoxOk 23
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_12 :
    pcp108_odBoxOk 23
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_13 :
    pcp108_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_14 :
    pcp108_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_15 :
    pcp108_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od23_s0_16 :
    pcp108_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp108_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨49, 50, 2, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 7, 0, false⟩,
   ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp108_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 23 48 1 48 1 48 2 pcp108_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od23_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od23_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 23
        48 2 48 1) :=
  pcp108_oddSeg 23 48 2 (by decide) 48 1 (by decide)
    pcp108_od23_s0_boxes rfl pcp108_od23_s0_ok

theorem pcp108_od24_s0_0 :
    pcp108_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_1 :
    pcp108_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_2 :
    pcp108_odBoxOk 24
      ⟨26, 27, 1, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_3 :
    pcp108_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_4 :
    pcp108_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_5 :
    pcp108_odBoxOk 24
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_6 :
    pcp108_odBoxOk 24
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_7 :
    pcp108_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_8 :
    pcp108_odBoxOk 24
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_9 :
    pcp108_odBoxOk 24
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_10 :
    pcp108_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_11 :
    pcp108_odBoxOk 24
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_12 :
    pcp108_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_13 :
    pcp108_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_14 :
    pcp108_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od24_s0_15 :
    pcp108_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp108_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 6, 0, true⟩, ⟨51, 52, 2, 23, 8, 0, false⟩, ⟨26, 27, 1, 22, 8, 1, false⟩,
   ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 34, 1, 16, 8, 0, false⟩,
   ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp108_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 24 48 1 48 1 50 2 pcp108_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od24_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od24_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 24
        50 2 48 1) :=
  pcp108_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp108_od24_s0_boxes rfl pcp108_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
