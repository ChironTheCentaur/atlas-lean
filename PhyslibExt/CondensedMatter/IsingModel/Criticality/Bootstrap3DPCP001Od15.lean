/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od19_s0_0 :
    pcp001_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_1 :
    pcp001_odBoxOk 19
      ⟨81, 83, 4, 28, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_2 :
    pcp001_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_3 :
    pcp001_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_4 :
    pcp001_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_5 :
    pcp001_odBoxOk 19
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_6 :
    pcp001_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_7 :
    pcp001_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_8 :
    pcp001_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_9 :
    pcp001_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_10 :
    pcp001_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_11 :
    pcp001_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_12 :
    pcp001_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_13 :
    pcp001_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_14 :
    pcp001_odBoxOk 19
      ⟨105, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_15 :
    pcp001_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_16 :
    pcp001_odBoxOk 19
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_17 :
    pcp001_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_18 :
    pcp001_odBoxOk 19
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_19 :
    pcp001_odBoxOk 19
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_20 :
    pcp001_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_21 :
    pcp001_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_22 :
    pcp001_odBoxOk 19
      ⟨137, 145, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_23 :
    pcp001_odBoxOk 19
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_24 :
    pcp001_odBoxOk 19
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_25 :
    pcp001_odBoxOk 19
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_26 :
    pcp001_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_27 :
    pcp001_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od19_s0_28 :
    pcp001_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp001_od19_s0_boxes : List OddFastBox :=
  [⟨80, 81, 4, 28, 6, 1, true⟩, ⟨81, 83, 4, 28, 10, 1, true⟩, ⟨83, 84, 4, 28, 6, 1, false⟩,
   ⟨84, 85, 4, 27, 6, 1, false⟩, ⟨85, 87, 4, 27, 8, 1, false⟩, ⟨87, 89, 4, 27, 8, 1, false⟩,
   ⟨89, 91, 4, 26, 7, 1, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩,
   ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 5, 1, false⟩, ⟨105, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 113, 4, 21, 6, 1, false⟩, ⟨113, 117, 4, 20, 8, 0, false⟩, ⟨117, 121, 4, 19, 6, 0, false⟩,
   ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 145, 4, 14, 8, 1, false⟩, ⟨145, 153, 4, 12, 7, 0, false⟩,
   ⟨153, 161, 4, 10, 6, 0, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp001_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 19 48 1 384 8 80 4 pcp001_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od19_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od19_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 19
        80 4 384 8) :=
  pcp001_oddSeg 19 80 4 (by decide) 384 8 (by decide)
    pcp001_od19_s0_boxes rfl pcp001_od19_s0_ok

theorem pcp001_od20_s0_0 :
    pcp001_odBoxOk 20
      ⟨84, 85, 4, 27, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_1 :
    pcp001_odBoxOk 20
      ⟨85, 86, 4, 27, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_2 :
    pcp001_odBoxOk 20
      ⟨86, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_3 :
    pcp001_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_4 :
    pcp001_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_5 :
    pcp001_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_6 :
    pcp001_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_7 :
    pcp001_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_8 :
    pcp001_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_9 :
    pcp001_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_10 :
    pcp001_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_11 :
    pcp001_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_12 :
    pcp001_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_13 :
    pcp001_odBoxOk 20
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_14 :
    pcp001_odBoxOk 20
      ⟨111, 115, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_15 :
    pcp001_odBoxOk 20
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_16 :
    pcp001_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_17 :
    pcp001_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_18 :
    pcp001_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_19 :
    pcp001_odBoxOk 20
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_20 :
    pcp001_odBoxOk 20
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_21 :
    pcp001_odBoxOk 20
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_22 :
    pcp001_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_23 :
    pcp001_odBoxOk 20
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_24 :
    pcp001_odBoxOk 20
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_25 :
    pcp001_odBoxOk 20
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_26 :
    pcp001_odBoxOk 20
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_27 :
    pcp001_odBoxOk 20
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_28 :
    pcp001_odBoxOk 20
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_29 :
    pcp001_odBoxOk 20
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_30 :
    pcp001_odBoxOk 20
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_31 :
    pcp001_odBoxOk 20
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_32 :
    pcp001_odBoxOk 20
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od20_s0_33 :
    pcp001_odBoxOk 20
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp001_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 8, 1, true⟩, ⟨85, 86, 4, 27, 6, 1, true⟩, ⟨86, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 8, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 95, 4, 25, 5, 1, false⟩, ⟨95, 97, 4, 25, 5, 1, false⟩, ⟨97, 99, 4, 24, 5, 1, false⟩,
   ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩, ⟨103, 105, 4, 23, 5, 1, false⟩,
   ⟨105, 107, 4, 22, 5, 1, false⟩, ⟨107, 111, 4, 22, 7, 1, false⟩, ⟨111, 115, 4, 21, 6, 1, false⟩,
   ⟨115, 119, 4, 20, 6, 1, false⟩, ⟨119, 123, 4, 19, 5, 1, false⟩, ⟨123, 127, 4, 18, 5, 1, false⟩,
   ⟨127, 131, 4, 17, 5, 1, false⟩, ⟨131, 135, 4, 16, 7, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 4, 0, false⟩, ⟨179, 183, 4, 4, 3, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp001_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 20 48 1 192 4 84 4 pcp001_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od20_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od20_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 20
        84 4 192 4) :=
  pcp001_oddSeg 20 84 4 (by decide) 192 4 (by decide)
    pcp001_od20_s0_boxes rfl pcp001_od20_s0_ok

theorem pcp001_od21_s0_0 :
    pcp001_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_1 :
    pcp001_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_2 :
    pcp001_odBoxOk 21
      ⟨91, 93, 4, 26, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_3 :
    pcp001_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_4 :
    pcp001_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_5 :
    pcp001_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_6 :
    pcp001_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_7 :
    pcp001_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_8 :
    pcp001_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_9 :
    pcp001_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_10 :
    pcp001_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_11 :
    pcp001_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_12 :
    pcp001_odBoxOk 21
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_13 :
    pcp001_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_14 :
    pcp001_odBoxOk 21
      ⟨119, 123, 4, 19, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_15 :
    pcp001_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_16 :
    pcp001_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_17 :
    pcp001_odBoxOk 21
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_18 :
    pcp001_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_19 :
    pcp001_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_20 :
    pcp001_odBoxOk 21
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_21 :
    pcp001_odBoxOk 21
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_22 :
    pcp001_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_23 :
    pcp001_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_24 :
    pcp001_odBoxOk 21
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od21_s0_25 :
    pcp001_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp001_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 10, 1, false⟩,
   ⟨93, 95, 4, 25, 7, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩, ⟨97, 99, 4, 24, 7, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩,
   ⟨111, 115, 4, 21, 8, 1, false⟩, ⟨115, 119, 4, 20, 6, 1, false⟩,
   ⟨119, 123, 4, 19, 10, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩,
   ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩,
   ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 151, 4, 13, 7, 1, false⟩, ⟨151, 159, 4, 11, 6, 0, false⟩,
   ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp001_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 21 48 1 192 4 44 2 pcp001_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od21_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od21_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 21
        44 2 192 4) :=
  pcp001_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp001_od21_s0_boxes rfl pcp001_od21_s0_ok

theorem pcp001_od22_s0_0 :
    pcp001_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_1 :
    pcp001_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_2 :
    pcp001_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_3 :
    pcp001_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_4 :
    pcp001_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_5 :
    pcp001_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_6 :
    pcp001_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_7 :
    pcp001_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_8 :
    pcp001_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_9 :
    pcp001_odBoxOk 22
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_10 :
    pcp001_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_11 :
    pcp001_odBoxOk 22
      ⟨117, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_12 :
    pcp001_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_13 :
    pcp001_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_14 :
    pcp001_odBoxOk 22
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_15 :
    pcp001_odBoxOk 22
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_16 :
    pcp001_odBoxOk 22
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_17 :
    pcp001_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_18 :
    pcp001_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_19 :
    pcp001_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_20 :
    pcp001_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_21 :
    pcp001_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_22 :
    pcp001_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_23 :
    pcp001_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_24 :
    pcp001_odBoxOk 22
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_25 :
    pcp001_odBoxOk 22
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_26 :
    pcp001_odBoxOk 22
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_27 :
    pcp001_odBoxOk 22
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od22_s0_28 :
    pcp001_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp001_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 7, 1, true⟩, ⟨93, 95, 4, 25, 8, 4, true⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩,
   ⟨103, 105, 4, 23, 5, 1, false⟩, ⟨105, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 5, 1, false⟩,
   ⟨109, 113, 4, 21, 7, 1, false⟩, ⟨113, 117, 4, 20, 6, 1, false⟩, ⟨117, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 125, 4, 18, 5, 1, false⟩, ⟨125, 129, 4, 17, 5, 1, false⟩, ⟨129, 133, 4, 16, 7, 0, false⟩,
   ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩,
   ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 3, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp001_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 22 48 1 192 4 92 4 pcp001_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od22_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od22_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 22
        92 4 192 4) :=
  pcp001_oddSeg 22 92 4 (by decide) 192 4 (by decide)
    pcp001_od22_s0_boxes rfl pcp001_od22_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
