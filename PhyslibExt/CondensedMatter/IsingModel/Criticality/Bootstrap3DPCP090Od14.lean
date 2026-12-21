/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od20_s0_0 :
    pcp090_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_1 :
    pcp090_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_2 :
    pcp090_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_3 :
    pcp090_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_4 :
    pcp090_odBoxOk 20
      ⟨91, 93, 4, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_5 :
    pcp090_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_6 :
    pcp090_odBoxOk 20
      ⟨95, 99, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_7 :
    pcp090_odBoxOk 20
      ⟨99, 103, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_8 :
    pcp090_odBoxOk 20
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_9 :
    pcp090_odBoxOk 20
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_10 :
    pcp090_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_11 :
    pcp090_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_12 :
    pcp090_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_13 :
    pcp090_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_14 :
    pcp090_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_15 :
    pcp090_odBoxOk 20
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_16 :
    pcp090_odBoxOk 20
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_17 :
    pcp090_odBoxOk 20
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_18 :
    pcp090_odBoxOk 20
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_19 :
    pcp090_odBoxOk 20
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_20 :
    pcp090_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_21 :
    pcp090_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od20_s0_22 :
    pcp090_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp090_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨86, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 7, 1, false⟩,
   ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 8, 0, false⟩, ⟨93, 95, 4, 25, 6, 0, false⟩,
   ⟨95, 99, 4, 25, 8, 1, false⟩, ⟨99, 103, 4, 24, 7, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 139, 4, 16, 7, 0, false⟩, ⟨139, 147, 4, 14, 6, 0, false⟩, ⟨147, 155, 4, 12, 6, 0, false⟩,
   ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp090_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 20 48 1 384 8 42 2 pcp090_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od20_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od20_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 20
        42 2 384 8) :=
  pcp090_oddSeg 20 42 2 (by decide) 384 8 (by decide)
    pcp090_od20_s0_boxes rfl pcp090_od20_s0_ok

theorem pcp090_od21_s0_0 :
    pcp090_odBoxOk 21
      ⟨44, 45, 2, 26, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_1 :
    pcp090_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_2 :
    pcp090_odBoxOk 21
      ⟨91, 92, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_3 :
    pcp090_odBoxOk 21
      ⟨46, 47, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_4 :
    pcp090_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_5 :
    pcp090_odBoxOk 21
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_6 :
    pcp090_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_7 :
    pcp090_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_8 :
    pcp090_odBoxOk 21
      ⟨51, 52, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_9 :
    pcp090_odBoxOk 21
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_10 :
    pcp090_odBoxOk 21
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_11 :
    pcp090_odBoxOk 21
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_12 :
    pcp090_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_13 :
    pcp090_odBoxOk 21
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_14 :
    pcp090_odBoxOk 21
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_15 :
    pcp090_odBoxOk 21
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_16 :
    pcp090_odBoxOk 21
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_17 :
    pcp090_odBoxOk 21
      ⟨61, 63, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_18 :
    pcp090_odBoxOk 21
      ⟨63, 65, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_19 :
    pcp090_odBoxOk 21
      ⟨65, 67, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_20 :
    pcp090_odBoxOk 21
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_21 :
    pcp090_odBoxOk 21
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_22 :
    pcp090_odBoxOk 21
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_23 :
    pcp090_odBoxOk 21
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_24 :
    pcp090_odBoxOk 21
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_25 :
    pcp090_odBoxOk 21
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_26 :
    pcp090_odBoxOk 21
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_27 :
    pcp090_odBoxOk 21
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_28 :
    pcp090_odBoxOk 21
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_29 :
    pcp090_odBoxOk 21
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_30 :
    pcp090_odBoxOk 21
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_31 :
    pcp090_odBoxOk 21
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_32 :
    pcp090_odBoxOk 21
      ⟨91, 95, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od21_s0_33 :
    pcp090_odBoxOk 21
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp090_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 10, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 92, 4, 26, 5, 1, false⟩,
   ⟨46, 47, 2, 25, 7, 1, false⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 6, 1, false⟩,
   ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 6, 1, false⟩, ⟨51, 52, 2, 23, 5, 1, false⟩,
   ⟨52, 53, 2, 22, 5, 1, false⟩, ⟨53, 54, 2, 22, 5, 1, false⟩, ⟨54, 55, 2, 21, 7, 0, false⟩,
   ⟨55, 56, 2, 21, 6, 0, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩, ⟨57, 58, 2, 20, 5, 0, false⟩,
   ⟨58, 59, 2, 19, 5, 0, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩, ⟨61, 63, 2, 18, 7, 1, false⟩,
   ⟨63, 65, 2, 17, 6, 1, false⟩, ⟨65, 67, 2, 16, 8, 0, false⟩, ⟨67, 69, 2, 15, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 6, 0, false⟩, ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 4, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 95, 2, 3, 3, 1, false⟩,
   ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp090_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 21 48 1 96 2 44 2 pcp090_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od21_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od21_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 21
        44 2 96 2) :=
  pcp090_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp090_od21_s0_boxes rfl pcp090_od21_s0_ok

theorem pcp090_od22_s0_0 :
    pcp090_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_1 :
    pcp090_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_2 :
    pcp090_odBoxOk 22
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_3 :
    pcp090_odBoxOk 22
      ⟨97, 99, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_4 :
    pcp090_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_5 :
    pcp090_odBoxOk 22
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_6 :
    pcp090_odBoxOk 22
      ⟨105, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_7 :
    pcp090_odBoxOk 22
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_8 :
    pcp090_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_9 :
    pcp090_odBoxOk 22
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_10 :
    pcp090_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_11 :
    pcp090_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_12 :
    pcp090_odBoxOk 22
      ⟨129, 137, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_13 :
    pcp090_odBoxOk 22
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_14 :
    pcp090_odBoxOk 22
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_15 :
    pcp090_odBoxOk 22
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_16 :
    pcp090_odBoxOk 22
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_17 :
    pcp090_odBoxOk 22
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_18 :
    pcp090_odBoxOk 22
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od22_s0_19 :
    pcp090_odBoxOk 22
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp090_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨94, 95, 4, 25, 5, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 99, 4, 24, 8, 0, false⟩, ⟨99, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 109, 4, 22, 7, 0, false⟩, ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 6, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩,
   ⟨129, 137, 4, 16, 8, 1, false⟩, ⟨137, 145, 4, 14, 6, 0, false⟩, ⟨145, 153, 4, 12, 6, 0, false⟩,
   ⟨153, 161, 4, 10, 5, 0, false⟩, ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp090_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 22 48 1 384 8 46 2 pcp090_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od22_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od22_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 22
        46 2 384 8) :=
  pcp090_oddSeg 22 46 2 (by decide) 384 8 (by decide)
    pcp090_od22_s0_boxes rfl pcp090_od22_s0_ok

theorem pcp090_od23_s0_0 :
    pcp090_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_1 :
    pcp090_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_2 :
    pcp090_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_3 :
    pcp090_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_4 :
    pcp090_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_5 :
    pcp090_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_6 :
    pcp090_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_7 :
    pcp090_odBoxOk 23
      ⟨109, 111, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_8 :
    pcp090_odBoxOk 23
      ⟨111, 113, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_9 :
    pcp090_odBoxOk 23
      ⟨113, 115, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_10 :
    pcp090_odBoxOk 23
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_11 :
    pcp090_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_12 :
    pcp090_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_13 :
    pcp090_odBoxOk 23
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_14 :
    pcp090_odBoxOk 23
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_15 :
    pcp090_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_16 :
    pcp090_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_17 :
    pcp090_odBoxOk 23
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_18 :
    pcp090_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_19 :
    pcp090_odBoxOk 23
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_20 :
    pcp090_odBoxOk 23
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_21 :
    pcp090_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_22 :
    pcp090_odBoxOk 23
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_23 :
    pcp090_odBoxOk 23
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_24 :
    pcp090_odBoxOk 23
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_25 :
    pcp090_odBoxOk 23
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_26 :
    pcp090_odBoxOk 23
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_27 :
    pcp090_odBoxOk 23
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_28 :
    pcp090_odBoxOk 23
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od23_s0_29 :
    pcp090_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp090_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 8, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 5, 1, false⟩, ⟨111, 113, 4, 21, 5, 1, false⟩,
   ⟨113, 115, 4, 20, 8, 0, false⟩, ⟨115, 117, 4, 20, 7, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩,
   ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 8, 1, false⟩, ⟨125, 129, 4, 17, 7, 1, false⟩,
   ⟨129, 133, 4, 16, 6, 1, false⟩, ⟨133, 137, 4, 15, 6, 1, false⟩, ⟨137, 141, 4, 14, 7, 0, false⟩,
   ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp090_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 23 48 1 192 4 48 2 pcp090_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od23_s0_29 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od23_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 23
        48 2 192 4) :=
  pcp090_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp090_od23_s0_boxes rfl pcp090_od23_s0_ok

theorem pcp090_od24_s0_0 :
    pcp090_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_1 :
    pcp090_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_2 :
    pcp090_odBoxOk 24
      ⟨52, 53, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_3 :
    pcp090_odBoxOk 24
      ⟨53, 55, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_4 :
    pcp090_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_5 :
    pcp090_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_6 :
    pcp090_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_7 :
    pcp090_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_8 :
    pcp090_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_9 :
    pcp090_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_10 :
    pcp090_odBoxOk 24
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_11 :
    pcp090_odBoxOk 24
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_12 :
    pcp090_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_13 :
    pcp090_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_14 :
    pcp090_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_15 :
    pcp090_odBoxOk 24
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od24_s0_16 :
    pcp090_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 9, 1, false⟩, ⟨52, 53, 2, 22, 8, 0, false⟩,
   ⟨53, 55, 2, 22, 10, 1, false⟩, ⟨55, 57, 2, 21, 7, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 71, 2, 15, 7, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp090_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 24 48 1 96 2 50 2 pcp090_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od24_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od24_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 24
        50 2 96 2) :=
  pcp090_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp090_od24_s0_boxes rfl pcp090_od24_s0_ok

theorem pcp090_od25_s0_0 :
    pcp090_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_1 :
    pcp090_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_2 :
    pcp090_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_3 :
    pcp090_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_4 :
    pcp090_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_5 :
    pcp090_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_6 :
    pcp090_odBoxOk 25
      ⟨115, 117, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_7 :
    pcp090_odBoxOk 25
      ⟨117, 119, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_8 :
    pcp090_odBoxOk 25
      ⟨119, 121, 4, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_9 :
    pcp090_odBoxOk 25
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_10 :
    pcp090_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_11 :
    pcp090_odBoxOk 25
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_12 :
    pcp090_odBoxOk 25
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_13 :
    pcp090_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_14 :
    pcp090_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_15 :
    pcp090_odBoxOk 25
      ⟨141, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_16 :
    pcp090_odBoxOk 25
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_17 :
    pcp090_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_18 :
    pcp090_odBoxOk 25
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_19 :
    pcp090_odBoxOk 25
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_20 :
    pcp090_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_21 :
    pcp090_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_22 :
    pcp090_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_23 :
    pcp090_odBoxOk 25
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_24 :
    pcp090_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_25 :
    pcp090_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od25_s0_26 :
    pcp090_odBoxOk 25
      ⟨185, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp090_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 5, 1, false⟩, ⟨117, 119, 4, 19, 5, 1, false⟩, ⟨119, 121, 4, 19, 9, 0, false⟩,
   ⟨121, 123, 4, 18, 7, 0, false⟩, ⟨123, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 8, 1, false⟩,
   ⟨129, 133, 4, 16, 7, 1, false⟩, ⟨133, 137, 4, 15, 6, 1, false⟩, ⟨137, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 145, 4, 13, 8, 0, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 1, false⟩]
theorem pcp090_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 25 48 1 192 4 52 2 pcp090_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od25_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od25_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 25
        52 2 192 4) :=
  pcp090_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp090_od25_s0_boxes rfl pcp090_od25_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
