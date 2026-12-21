/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP062Core

/-!
# Parent Odd Continuum Chunk 14 for `[517/1000,324/625]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp062_od20_s0_0 :
    pcp062_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_1 :
    pcp062_odBoxOk 20
      ⟨85, 87, 4, 27, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_2 :
    pcp062_odBoxOk 20
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_3 :
    pcp062_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_4 :
    pcp062_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_5 :
    pcp062_odBoxOk 20
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_6 :
    pcp062_odBoxOk 20
      ⟨95, 97, 4, 25, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_7 :
    pcp062_odBoxOk 20
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_8 :
    pcp062_odBoxOk 20
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_9 :
    pcp062_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_10 :
    pcp062_odBoxOk 20
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_11 :
    pcp062_odBoxOk 20
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_12 :
    pcp062_odBoxOk 20
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_13 :
    pcp062_odBoxOk 20
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_14 :
    pcp062_odBoxOk 20
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_15 :
    pcp062_odBoxOk 20
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_16 :
    pcp062_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_17 :
    pcp062_odBoxOk 20
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_18 :
    pcp062_odBoxOk 20
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_19 :
    pcp062_odBoxOk 20
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_20 :
    pcp062_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_21 :
    pcp062_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_22 :
    pcp062_odBoxOk 20
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_23 :
    pcp062_odBoxOk 20
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_24 :
    pcp062_odBoxOk 20
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_25 :
    pcp062_odBoxOk 20
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_26 :
    pcp062_odBoxOk 20
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_27 :
    pcp062_odBoxOk 20
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od20_s0_28 :
    pcp062_odBoxOk 20
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 7, 1, true⟩, ⟨85, 87, 4, 27, 9, 4, true⟩, ⟨87, 89, 4, 27, 8, 1, false⟩,
   ⟨89, 91, 4, 26, 7, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩,
   ⟨95, 97, 4, 25, 9, 0, false⟩, ⟨97, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 6, 0, false⟩,
   ⟨101, 103, 4, 23, 5, 0, false⟩, ⟨103, 105, 4, 23, 5, 0, false⟩, ⟨105, 107, 4, 22, 5, 0, false⟩,
   ⟨107, 111, 4, 22, 7, 1, false⟩, ⟨111, 115, 4, 21, 7, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 4, 0, false⟩,
   ⟨155, 163, 4, 10, 7, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp062_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 20 48 1 384 8 84 4 pcp062_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od20_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od20_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 20
        84 4 384 8) :=
  pcp062_oddSeg 20 84 4 (by decide) 384 8 (by decide)
    pcp062_od20_s0_boxes rfl pcp062_od20_s0_ok

theorem pcp062_od21_s0_0 :
    pcp062_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_1 :
    pcp062_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_2 :
    pcp062_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_3 :
    pcp062_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_4 :
    pcp062_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_5 :
    pcp062_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_6 :
    pcp062_odBoxOk 21
      ⟨99, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_7 :
    pcp062_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_8 :
    pcp062_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_9 :
    pcp062_odBoxOk 21
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_10 :
    pcp062_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_11 :
    pcp062_odBoxOk 21
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_12 :
    pcp062_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_13 :
    pcp062_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_14 :
    pcp062_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_15 :
    pcp062_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_16 :
    pcp062_odBoxOk 21
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_17 :
    pcp062_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_18 :
    pcp062_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_19 :
    pcp062_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_20 :
    pcp062_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_21 :
    pcp062_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_22 :
    pcp062_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_23 :
    pcp062_odBoxOk 21
      ⟨161, 169, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_24 :
    pcp062_odBoxOk 21
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_25 :
    pcp062_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od21_s0_26 :
    pcp062_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 4, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 7, 0, false⟩, ⟨101, 103, 4, 23, 6, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩,
   ⟨105, 109, 4, 22, 8, 1, false⟩, ⟨109, 113, 4, 21, 7, 1, false⟩, ⟨113, 117, 4, 20, 7, 0, false⟩,
   ⟨117, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 169, 4, 8, 8, 1, false⟩,
   ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp062_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 21 48 1 384 8 44 2 pcp062_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od21_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od21_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 21
        44 2 384 8) :=
  pcp062_oddSeg 21 44 2 (by decide) 384 8 (by decide)
    pcp062_od21_s0_boxes rfl pcp062_od21_s0_ok

theorem pcp062_od22_s0_0 :
    pcp062_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_1 :
    pcp062_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_2 :
    pcp062_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_3 :
    pcp062_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_4 :
    pcp062_odBoxOk 22
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_5 :
    pcp062_odBoxOk 22
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_6 :
    pcp062_odBoxOk 22
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_7 :
    pcp062_odBoxOk 22
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_8 :
    pcp062_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_9 :
    pcp062_odBoxOk 22
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_10 :
    pcp062_odBoxOk 22
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_11 :
    pcp062_odBoxOk 22
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_12 :
    pcp062_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_13 :
    pcp062_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_14 :
    pcp062_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_15 :
    pcp062_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_16 :
    pcp062_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_17 :
    pcp062_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_18 :
    pcp062_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_19 :
    pcp062_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_20 :
    pcp062_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_21 :
    pcp062_odBoxOk 22
      ⟨155, 163, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_22 :
    pcp062_odBoxOk 22
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_23 :
    pcp062_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_24 :
    pcp062_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od22_s0_25 :
    pcp062_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨94, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 7, 0, false⟩,
   ⟨103, 105, 4, 23, 6, 0, false⟩, ⟨105, 107, 4, 22, 6, 0, false⟩, ⟨107, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 111, 4, 21, 5, 0, false⟩, ⟨111, 115, 4, 21, 7, 1, false⟩, ⟨115, 119, 4, 20, 7, 0, false⟩,
   ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 163, 4, 10, 8, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp062_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 22 48 1 384 8 46 2 pcp062_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od22_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od22_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 22
        46 2 384 8) :=
  pcp062_oddSeg 22 46 2 (by decide) 384 8 (by decide)
    pcp062_od22_s0_boxes rfl pcp062_od22_s0_ok

theorem pcp062_od23_s0_0 :
    pcp062_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_1 :
    pcp062_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_2 :
    pcp062_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_3 :
    pcp062_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_4 :
    pcp062_odBoxOk 23
      ⟨103, 105, 4, 23, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_5 :
    pcp062_odBoxOk 23
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_6 :
    pcp062_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_7 :
    pcp062_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_8 :
    pcp062_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_9 :
    pcp062_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_10 :
    pcp062_odBoxOk 23
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_11 :
    pcp062_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_12 :
    pcp062_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_13 :
    pcp062_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_14 :
    pcp062_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_15 :
    pcp062_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_16 :
    pcp062_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_17 :
    pcp062_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_18 :
    pcp062_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_19 :
    pcp062_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_20 :
    pcp062_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_21 :
    pcp062_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_22 :
    pcp062_odBoxOk 23
      ⟨167, 175, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_23 :
    pcp062_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od23_s0_24 :
    pcp062_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp062_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 10, 0, false⟩,
   ⟨105, 107, 4, 22, 7, 0, false⟩, ⟨107, 109, 4, 22, 6, 0, false⟩, ⟨109, 111, 4, 21, 6, 0, false⟩,
   ⟨111, 115, 4, 21, 8, 1, false⟩, ⟨115, 119, 4, 20, 7, 1, false⟩, ⟨119, 123, 4, 19, 7, 0, false⟩,
   ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩,
   ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩,
   ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 175, 4, 7, 7, 1, false⟩,
   ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp062_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 23 48 1 192 4 48 2 pcp062_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od23_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od23_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 23
        48 2 192 4) :=
  pcp062_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp062_od23_s0_boxes rfl pcp062_od23_s0_ok

theorem pcp062_od24_s0_0 :
    pcp062_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_1 :
    pcp062_odBoxOk 24
      ⟨102, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_2 :
    pcp062_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_3 :
    pcp062_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_4 :
    pcp062_odBoxOk 24
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_5 :
    pcp062_odBoxOk 24
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_6 :
    pcp062_odBoxOk 24
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_7 :
    pcp062_odBoxOk 24
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_8 :
    pcp062_odBoxOk 24
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_9 :
    pcp062_odBoxOk 24
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_10 :
    pcp062_odBoxOk 24
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_11 :
    pcp062_odBoxOk 24
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_12 :
    pcp062_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_13 :
    pcp062_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_14 :
    pcp062_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_15 :
    pcp062_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_16 :
    pcp062_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_17 :
    pcp062_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_18 :
    pcp062_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_19 :
    pcp062_odBoxOk 24
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_20 :
    pcp062_odBoxOk 24
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_21 :
    pcp062_odBoxOk 24
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od24_s0_22 :
    pcp062_odBoxOk 24
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp062_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨102, 103, 4, 23, 5, 1, false⟩, ⟨103, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 111, 4, 21, 6, 0, false⟩,
   ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 115, 4, 20, 5, 0, false⟩, ⟨115, 119, 4, 20, 7, 1, false⟩,
   ⟨119, 123, 4, 19, 7, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 167, 4, 9, 7, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp062_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 24 48 1 192 4 50 2 pcp062_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od24_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od24_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 24
        50 2 192 4) :=
  pcp062_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp062_od24_s0_boxes rfl pcp062_od24_s0_ok

theorem pcp062_od25_s0_0 :
    pcp062_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_1 :
    pcp062_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_2 :
    pcp062_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_3 :
    pcp062_odBoxOk 25
      ⟨109, 111, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_4 :
    pcp062_odBoxOk 25
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_5 :
    pcp062_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_6 :
    pcp062_odBoxOk 25
      ⟨115, 119, 4, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_7 :
    pcp062_odBoxOk 25
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_8 :
    pcp062_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_9 :
    pcp062_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_10 :
    pcp062_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_11 :
    pcp062_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_12 :
    pcp062_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_13 :
    pcp062_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_14 :
    pcp062_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_15 :
    pcp062_odBoxOk 25
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_16 :
    pcp062_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_17 :
    pcp062_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_18 :
    pcp062_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_19 :
    pcp062_odBoxOk 25
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_20 :
    pcp062_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_21 :
    pcp062_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od25_s0_22 :
    pcp062_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 8, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 8, 0, false⟩, ⟨111, 113, 4, 21, 7, 0, false⟩, ⟨113, 115, 4, 20, 6, 0, false⟩,
   ⟨115, 119, 4, 20, 9, 1, false⟩, ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 8, 0, false⟩,
   ⟨127, 131, 4, 17, 7, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 179, 4, 6, 6, 1, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp062_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 25 48 1 384 8 52 2 pcp062_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od25_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od25_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 25
        52 2 384 8) :=
  pcp062_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp062_od25_s0_boxes rfl pcp062_od25_s0_ok

theorem pcp062_od26_s0_0 :
    pcp062_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_1 :
    pcp062_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_2 :
    pcp062_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_3 :
    pcp062_odBoxOk 26
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_4 :
    pcp062_odBoxOk 26
      ⟨58, 59, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_5 :
    pcp062_odBoxOk 26
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_6 :
    pcp062_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_7 :
    pcp062_odBoxOk 26
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_8 :
    pcp062_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_9 :
    pcp062_odBoxOk 26
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_10 :
    pcp062_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_11 :
    pcp062_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_12 :
    pcp062_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_13 :
    pcp062_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_14 :
    pcp062_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_15 :
    pcp062_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_16 :
    pcp062_odBoxOk 26
      ⟨40, 42, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_17 :
    pcp062_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_18 :
    pcp062_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp062_od26_s0_19 :
    pcp062_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp062_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 9, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 58, 2, 20, 7, 0, false⟩, ⟨58, 59, 2, 19, 6, 0, false⟩, ⟨59, 60, 2, 19, 6, 0, false⟩,
   ⟨30, 31, 1, 18, 7, 1, false⟩, ⟨31, 32, 1, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 7, 1, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp062_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp062_pPos pcp062_pNeg pcp062_pPosCol pcp062_pNegCol
      2585 2592 6970 6980 5000 26 48 1 48 1 54 2 pcp062_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp062_od26_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp062_od26_s0 :
    OnRect 2585 2592 6970 6980 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp062_alpha 48 1 26
        54 2 48 1) :=
  pcp062_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp062_od26_s0_boxes rfl pcp062_od26_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
