/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Odd Continuum Chunk 13 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_od20_s0_0 :
    pcp131_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_1 :
    pcp131_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_2 :
    pcp131_odBoxOk 20
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_3 :
    pcp131_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_4 :
    pcp131_odBoxOk 20
      ⟨91, 95, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_5 :
    pcp131_odBoxOk 20
      ⟨95, 99, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_6 :
    pcp131_odBoxOk 20
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_7 :
    pcp131_odBoxOk 20
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_8 :
    pcp131_odBoxOk 20
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_9 :
    pcp131_odBoxOk 20
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_10 :
    pcp131_odBoxOk 20
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_11 :
    pcp131_odBoxOk 20
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_12 :
    pcp131_odBoxOk 20
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_13 :
    pcp131_odBoxOk 20
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_14 :
    pcp131_odBoxOk 20
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_15 :
    pcp131_odBoxOk 20
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_16 :
    pcp131_odBoxOk 20
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_17 :
    pcp131_odBoxOk 20
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_18 :
    pcp131_odBoxOk 20
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od20_s0_19 :
    pcp131_odBoxOk 20
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨86, 87, 4, 27, 5, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩,
   ⟨89, 91, 4, 26, 7, 0, false⟩, ⟨91, 95, 4, 26, 9, 1, false⟩, ⟨95, 99, 4, 25, 7, 0, false⟩,
   ⟨99, 103, 4, 24, 6, 0, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 127, 4, 19, 7, 0, false⟩,
   ⟨127, 135, 4, 17, 6, 0, false⟩, ⟨135, 143, 4, 15, 6, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 20 48 1 192 4 42 2 pcp131_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od20_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od20_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 20
        42 2 192 4) :=
  pcp131_oddSeg 20 42 2 (by decide) 192 4 (by decide)
    pcp131_od20_s0_boxes rfl pcp131_od20_s0_ok

theorem pcp131_od21_s0_0 :
    pcp131_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_1 :
    pcp131_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_2 :
    pcp131_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_3 :
    pcp131_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_4 :
    pcp131_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_5 :
    pcp131_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_6 :
    pcp131_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_7 :
    pcp131_odBoxOk 21
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_8 :
    pcp131_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_9 :
    pcp131_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_10 :
    pcp131_odBoxOk 21
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_11 :
    pcp131_odBoxOk 21
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_12 :
    pcp131_odBoxOk 21
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_13 :
    pcp131_odBoxOk 21
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_14 :
    pcp131_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_15 :
    pcp131_odBoxOk 21
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_16 :
    pcp131_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_17 :
    pcp131_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_18 :
    pcp131_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_19 :
    pcp131_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_20 :
    pcp131_odBoxOk 21
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_21 :
    pcp131_odBoxOk 21
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_22 :
    pcp131_odBoxOk 21
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_23 :
    pcp131_odBoxOk 21
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_24 :
    pcp131_odBoxOk 21
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_25 :
    pcp131_odBoxOk 21
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od21_s0_26 :
    pcp131_odBoxOk 21
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 1, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩,
   ⟨105, 107, 4, 22, 6, 0, false⟩, ⟨107, 109, 4, 22, 5, 0, false⟩, ⟨109, 111, 4, 21, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 7, 1, false⟩, ⟨115, 119, 4, 20, 7, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 4, 0, false⟩,
   ⟨147, 155, 4, 12, 6, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩,
   ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp131_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 21 48 1 384 8 44 2 pcp131_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od21_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od21_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 21
        44 2 384 8) :=
  pcp131_oddSeg 21 44 2 (by decide) 384 8 (by decide)
    pcp131_od21_s0_boxes rfl pcp131_od21_s0_ok

theorem pcp131_od22_s0_0 :
    pcp131_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_1 :
    pcp131_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_2 :
    pcp131_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_3 :
    pcp131_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_4 :
    pcp131_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_5 :
    pcp131_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_6 :
    pcp131_odBoxOk 22
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_7 :
    pcp131_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_8 :
    pcp131_odBoxOk 22
      ⟨59, 63, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_9 :
    pcp131_odBoxOk 22
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_10 :
    pcp131_odBoxOk 22
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_11 :
    pcp131_odBoxOk 22
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_12 :
    pcp131_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_13 :
    pcp131_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_14 :
    pcp131_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_15 :
    pcp131_odBoxOk 22
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od22_s0_16 :
    pcp131_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 8, 1, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 63, 2, 19, 8, 1, false⟩,
   ⟨63, 67, 2, 17, 6, 0, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 5, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp131_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 22 48 1 96 2 46 2 pcp131_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od22_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od22_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 22
        46 2 96 2) :=
  pcp131_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp131_od22_s0_boxes rfl pcp131_od22_s0_ok

theorem pcp131_od23_s0_0 :
    pcp131_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_1 :
    pcp131_odBoxOk 23
      ⟨98, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_2 :
    pcp131_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_3 :
    pcp131_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_4 :
    pcp131_odBoxOk 23
      ⟨103, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_5 :
    pcp131_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_6 :
    pcp131_odBoxOk 23
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_7 :
    pcp131_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_8 :
    pcp131_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_9 :
    pcp131_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_10 :
    pcp131_odBoxOk 23
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_11 :
    pcp131_odBoxOk 23
      ⟨117, 119, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_12 :
    pcp131_odBoxOk 23
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_13 :
    pcp131_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_14 :
    pcp131_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_15 :
    pcp131_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_16 :
    pcp131_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_17 :
    pcp131_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_18 :
    pcp131_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_19 :
    pcp131_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_20 :
    pcp131_odBoxOk 23
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_21 :
    pcp131_odBoxOk 23
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_22 :
    pcp131_odBoxOk 23
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_23 :
    pcp131_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od23_s0_24 :
    pcp131_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨98, 99, 4, 24, 7, 0, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 8, 0, false⟩, ⟨105, 107, 4, 22, 7, 0, false⟩,
   ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 111, 4, 21, 6, 0, false⟩, ⟨111, 113, 4, 21, 6, 0, false⟩,
   ⟨113, 115, 4, 20, 6, 0, false⟩, ⟨115, 117, 4, 20, 5, 0, false⟩, ⟨117, 119, 4, 19, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 7, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 8, 0, false⟩,
   ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 23 48 1 192 4 48 2 pcp131_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od23_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od23_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 23
        48 2 192 4) :=
  pcp131_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp131_od23_s0_boxes rfl pcp131_od23_s0_ok

theorem pcp131_od24_s0_0 :
    pcp131_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_1 :
    pcp131_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_2 :
    pcp131_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_3 :
    pcp131_odBoxOk 24
      ⟨53, 55, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_4 :
    pcp131_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_5 :
    pcp131_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_6 :
    pcp131_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_7 :
    pcp131_odBoxOk 24
      ⟨61, 65, 2, 18, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_8 :
    pcp131_odBoxOk 24
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_9 :
    pcp131_odBoxOk 24
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_10 :
    pcp131_odBoxOk 24
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_11 :
    pcp131_odBoxOk 24
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_12 :
    pcp131_odBoxOk 24
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_13 :
    pcp131_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od24_s0_14 :
    pcp131_odBoxOk 24
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp131_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 8, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 65, 2, 18, 9, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩,
   ⟨69, 73, 2, 14, 6, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp131_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 24 48 1 96 2 50 2 pcp131_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od24_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od24_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 24
        50 2 96 2) :=
  pcp131_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp131_od24_s0_boxes rfl pcp131_od24_s0_ok

theorem pcp131_od25_s0_0 :
    pcp131_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_1 :
    pcp131_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_2 :
    pcp131_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_3 :
    pcp131_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_4 :
    pcp131_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_5 :
    pcp131_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_6 :
    pcp131_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_7 :
    pcp131_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_8 :
    pcp131_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_9 :
    pcp131_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_10 :
    pcp131_odBoxOk 25
      ⟨123, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_11 :
    pcp131_odBoxOk 25
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_12 :
    pcp131_odBoxOk 25
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_13 :
    pcp131_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_14 :
    pcp131_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_15 :
    pcp131_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_16 :
    pcp131_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_17 :
    pcp131_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_18 :
    pcp131_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_19 :
    pcp131_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_20 :
    pcp131_odBoxOk 25
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_21 :
    pcp131_odBoxOk 25
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_22 :
    pcp131_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od25_s0_23 :
    pcp131_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨106, 107, 4, 22, 6, 0, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 7, 0, false⟩, ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 115, 4, 20, 6, 0, false⟩,
   ⟨115, 117, 4, 20, 6, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩,
   ⟨121, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 7, 1, false⟩,
   ⟨129, 133, 4, 16, 7, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩,
   ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp131_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 25 48 1 384 8 52 2 pcp131_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od25_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od25_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 25
        52 2 384 8) :=
  pcp131_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp131_od25_s0_boxes rfl pcp131_od25_s0_ok

theorem pcp131_od26_s0_0 :
    pcp131_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_1 :
    pcp131_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_2 :
    pcp131_odBoxOk 26
      ⟨28, 29, 1, 20, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_3 :
    pcp131_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_4 :
    pcp131_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_5 :
    pcp131_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_6 :
    pcp131_odBoxOk 26
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_7 :
    pcp131_odBoxOk 26
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_8 :
    pcp131_odBoxOk 26
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_9 :
    pcp131_odBoxOk 26
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_10 :
    pcp131_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_11 :
    pcp131_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_12 :
    pcp131_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od26_s0_13 :
    pcp131_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 3, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨28, 29, 1, 20, 10, 1, false⟩,
   ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp131_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 26 48 1 48 1 54 2 pcp131_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od26_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od26_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 26
        54 2 48 1) :=
  pcp131_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp131_od26_s0_boxes rfl pcp131_od26_s0_ok

theorem pcp131_od27_s0_0 :
    pcp131_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_1 :
    pcp131_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_2 :
    pcp131_odBoxOk 27
      ⟨115, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_3 :
    pcp131_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_4 :
    pcp131_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_5 :
    pcp131_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_6 :
    pcp131_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_7 :
    pcp131_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_8 :
    pcp131_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_9 :
    pcp131_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_10 :
    pcp131_odBoxOk 27
      ⟨131, 135, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_11 :
    pcp131_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_12 :
    pcp131_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_13 :
    pcp131_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_14 :
    pcp131_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_15 :
    pcp131_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_16 :
    pcp131_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_17 :
    pcp131_odBoxOk 27
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_18 :
    pcp131_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_19 :
    pcp131_odBoxOk 27
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_20 :
    pcp131_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od27_s0_21 :
    pcp131_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 6, 0, true⟩, ⟨114, 115, 4, 20, 5, 0, false⟩, ⟨115, 117, 4, 20, 8, 0, false⟩,
   ⟨117, 119, 4, 19, 6, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 123, 4, 18, 6, 0, false⟩,
   ⟨123, 125, 4, 18, 6, 0, false⟩, ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 135, 4, 16, 8, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp131_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 27 48 1 192 4 56 2 pcp131_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od27_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od27_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 27
        56 2 192 4) :=
  pcp131_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp131_od27_s0_boxes rfl pcp131_od27_s0_ok

theorem pcp131_od28_s0_0 :
    pcp131_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_1 :
    pcp131_odBoxOk 28
      ⟨59, 60, 2, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_2 :
    pcp131_odBoxOk 28
      ⟨30, 31, 1, 18, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_3 :
    pcp131_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_4 :
    pcp131_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_5 :
    pcp131_odBoxOk 28
      ⟨33, 35, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_6 :
    pcp131_odBoxOk 28
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_7 :
    pcp131_odBoxOk 28
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_8 :
    pcp131_odBoxOk 28
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_9 :
    pcp131_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_10 :
    pcp131_odBoxOk 28
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od28_s0_11 :
    pcp131_odBoxOk 28
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 8, 0, true⟩, ⟨59, 60, 2, 19, 9, 0, false⟩, ⟨30, 31, 1, 18, 11, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 35, 1, 15, 8, 0, false⟩,
   ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp131_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 28 48 1 48 1 58 2 pcp131_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od28_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od28_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 28
        58 2 48 1) :=
  pcp131_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp131_od28_s0_boxes rfl pcp131_od28_s0_ok

theorem pcp131_od29_s0_0 :
    pcp131_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_1 :
    pcp131_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_2 :
    pcp131_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_3 :
    pcp131_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_4 :
    pcp131_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_5 :
    pcp131_odBoxOk 29
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_6 :
    pcp131_odBoxOk 29
      ⟨133, 137, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_7 :
    pcp131_odBoxOk 29
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_8 :
    pcp131_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_9 :
    pcp131_odBoxOk 29
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_10 :
    pcp131_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_11 :
    pcp131_odBoxOk 29
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_12 :
    pcp131_odBoxOk 29
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_13 :
    pcp131_odBoxOk 29
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_14 :
    pcp131_odBoxOk 29
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_15 :
    pcp131_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_16 :
    pcp131_odBoxOk 29
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_17 :
    pcp131_odBoxOk 29
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od29_s0_18 :
    pcp131_odBoxOk 29
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨122, 123, 4, 18, 5, 0, false⟩, ⟨123, 125, 4, 18, 7, 0, false⟩,
   ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 8, 1, false⟩,
   ⟨133, 137, 4, 15, 8, 1, false⟩, ⟨137, 141, 4, 14, 7, 1, false⟩, ⟨141, 145, 4, 13, 7, 1, false⟩,
   ⟨145, 149, 4, 12, 7, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩,
   ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp131_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 29 48 1 384 8 60 2 pcp131_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od29_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od29_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 29
        60 2 384 8) :=
  pcp131_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp131_od29_s0_boxes rfl pcp131_od29_s0_ok

theorem pcp131_od30_s0_0 :
    pcp131_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_1 :
    pcp131_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_2 :
    pcp131_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_3 :
    pcp131_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_4 :
    pcp131_odBoxOk 30
      ⟨34, 36, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_5 :
    pcp131_odBoxOk 30
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_6 :
    pcp131_odBoxOk 30
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_7 :
    pcp131_odBoxOk 30
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_8 :
    pcp131_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_9 :
    pcp131_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od30_s0_10 :
    pcp131_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 0, true⟩, ⟨63, 64, 2, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 8, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 36, 1, 14, 9, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩,
   ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp131_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 30 48 1 48 1 62 2 pcp131_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od30_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od30_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 30
        62 2 48 1) :=
  pcp131_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp131_od30_s0_boxes rfl pcp131_od30_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
