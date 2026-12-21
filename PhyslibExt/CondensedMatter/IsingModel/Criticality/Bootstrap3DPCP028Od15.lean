/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP028Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,517/1000]x[541/400,34/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp028_od19_s0_0 :
    pcp028_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_1 :
    pcp028_odBoxOk 19
      ⟨81, 83, 4, 28, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_2 :
    pcp028_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_3 :
    pcp028_odBoxOk 19
      ⟨84, 85, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_4 :
    pcp028_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_5 :
    pcp028_odBoxOk 19
      ⟨87, 89, 4, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_6 :
    pcp028_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_7 :
    pcp028_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_8 :
    pcp028_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_9 :
    pcp028_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_10 :
    pcp028_odBoxOk 19
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_11 :
    pcp028_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_12 :
    pcp028_odBoxOk 19
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_13 :
    pcp028_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_14 :
    pcp028_odBoxOk 19
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_15 :
    pcp028_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_16 :
    pcp028_odBoxOk 19
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_17 :
    pcp028_odBoxOk 19
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_18 :
    pcp028_odBoxOk 19
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_19 :
    pcp028_odBoxOk 19
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_20 :
    pcp028_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_21 :
    pcp028_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_22 :
    pcp028_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_23 :
    pcp028_odBoxOk 19
      ⟨141, 149, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_24 :
    pcp028_odBoxOk 19
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_25 :
    pcp028_odBoxOk 19
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_26 :
    pcp028_odBoxOk 19
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_27 :
    pcp028_odBoxOk 19
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od19_s0_28 :
    pcp028_odBoxOk 19
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp028_od19_s0_boxes : List OddFastBox :=
  [⟨80, 81, 4, 28, 6, 1, true⟩, ⟨81, 83, 4, 28, 9, 1, true⟩, ⟨83, 84, 4, 28, 6, 1, false⟩,
   ⟨84, 85, 4, 27, 6, 1, false⟩, ⟨85, 87, 4, 27, 8, 1, false⟩, ⟨87, 89, 4, 27, 8, 1, false⟩,
   ⟨89, 91, 4, 26, 7, 1, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩,
   ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 5, 1, false⟩, ⟨105, 109, 4, 22, 8, 1, false⟩,
   ⟨109, 113, 4, 21, 6, 1, false⟩, ⟨113, 117, 4, 20, 7, 0, false⟩, ⟨117, 121, 4, 19, 6, 0, false⟩,
   ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 149, 4, 13, 8, 0, false⟩,
   ⟨149, 157, 4, 11, 6, 0, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp028_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 19 48 1 192 4 80 4 pcp028_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od19_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od19_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 19
        80 4 192 4) :=
  pcp028_oddSeg 19 80 4 (by decide) 192 4 (by decide)
    pcp028_od19_s0_boxes rfl pcp028_od19_s0_ok

theorem pcp028_od20_s0_0 :
    pcp028_odBoxOk 20
      ⟨84, 85, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_1 :
    pcp028_odBoxOk 20
      ⟨85, 86, 4, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_2 :
    pcp028_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_3 :
    pcp028_odBoxOk 20
      ⟨87, 89, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_4 :
    pcp028_odBoxOk 20
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_5 :
    pcp028_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_6 :
    pcp028_odBoxOk 20
      ⟨93, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_7 :
    pcp028_odBoxOk 20
      ⟨95, 97, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_8 :
    pcp028_odBoxOk 20
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_9 :
    pcp028_odBoxOk 20
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_10 :
    pcp028_odBoxOk 20
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_11 :
    pcp028_odBoxOk 20
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_12 :
    pcp028_odBoxOk 20
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_13 :
    pcp028_odBoxOk 20
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_14 :
    pcp028_odBoxOk 20
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_15 :
    pcp028_odBoxOk 20
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_16 :
    pcp028_odBoxOk 20
      ⟨119, 123, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_17 :
    pcp028_odBoxOk 20
      ⟨123, 127, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_18 :
    pcp028_odBoxOk 20
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_19 :
    pcp028_odBoxOk 20
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_20 :
    pcp028_odBoxOk 20
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_21 :
    pcp028_odBoxOk 20
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_22 :
    pcp028_odBoxOk 20
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_23 :
    pcp028_odBoxOk 20
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_24 :
    pcp028_odBoxOk 20
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_25 :
    pcp028_odBoxOk 20
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_26 :
    pcp028_odBoxOk 20
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_27 :
    pcp028_odBoxOk 20
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_28 :
    pcp028_odBoxOk 20
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_29 :
    pcp028_odBoxOk 20
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_30 :
    pcp028_odBoxOk 20
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_31 :
    pcp028_odBoxOk 20
      ⟨179, 183, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_32 :
    pcp028_odBoxOk 20
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od20_s0_33 :
    pcp028_odBoxOk 20
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od20_s0_boxes : List OddFastBox :=
  [⟨84, 85, 4, 27, 7, 1, true⟩, ⟨85, 86, 4, 27, 7, 1, true⟩, ⟨86, 87, 4, 27, 6, 1, false⟩,
   ⟨87, 89, 4, 27, 9, 1, false⟩, ⟨89, 91, 4, 26, 7, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 95, 4, 25, 5, 1, false⟩, ⟨95, 97, 4, 25, 5, 1, false⟩, ⟨97, 99, 4, 24, 5, 1, false⟩,
   ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩, ⟨103, 105, 4, 23, 7, 0, false⟩,
   ⟨105, 107, 4, 22, 6, 0, false⟩, ⟨107, 111, 4, 22, 7, 1, false⟩, ⟨111, 115, 4, 21, 7, 1, false⟩,
   ⟨115, 119, 4, 20, 6, 1, false⟩, ⟨119, 123, 4, 19, 6, 1, false⟩, ⟨123, 127, 4, 18, 5, 1, false⟩,
   ⟨127, 131, 4, 17, 7, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 4, 0, false⟩, ⟨179, 183, 4, 4, 3, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp028_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 20 48 1 192 4 84 4 pcp028_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od20_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od20_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 20
        84 4 192 4) :=
  pcp028_oddSeg 20 84 4 (by decide) 192 4 (by decide)
    pcp028_od20_s0_boxes rfl pcp028_od20_s0_ok

theorem pcp028_od21_s0_0 :
    pcp028_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_1 :
    pcp028_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_2 :
    pcp028_odBoxOk 21
      ⟨91, 92, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_3 :
    pcp028_odBoxOk 21
      ⟨46, 47, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_4 :
    pcp028_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_5 :
    pcp028_odBoxOk 21
      ⟨48, 49, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_6 :
    pcp028_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_7 :
    pcp028_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_8 :
    pcp028_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_9 :
    pcp028_odBoxOk 21
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_10 :
    pcp028_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_11 :
    pcp028_odBoxOk 21
      ⟨54, 55, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_12 :
    pcp028_odBoxOk 21
      ⟨55, 56, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_13 :
    pcp028_odBoxOk 21
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_14 :
    pcp028_odBoxOk 21
      ⟨29, 30, 1, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_15 :
    pcp028_odBoxOk 21
      ⟨30, 31, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_16 :
    pcp028_odBoxOk 21
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_17 :
    pcp028_odBoxOk 21
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_18 :
    pcp028_odBoxOk 21
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_19 :
    pcp028_odBoxOk 21
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_20 :
    pcp028_odBoxOk 21
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_21 :
    pcp028_odBoxOk 21
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_22 :
    pcp028_odBoxOk 21
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_23 :
    pcp028_odBoxOk 21
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_24 :
    pcp028_odBoxOk 21
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_25 :
    pcp028_odBoxOk 21
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od21_s0_26 :
    pcp028_odBoxOk 21
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 92, 4, 26, 6, 1, false⟩,
   ⟨46, 47, 2, 25, 8, 1, false⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 7, 1, false⟩,
   ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 6, 1, false⟩, ⟨51, 52, 2, 23, 6, 1, false⟩,
   ⟨52, 53, 2, 22, 6, 1, false⟩, ⟨53, 54, 2, 22, 6, 1, false⟩, ⟨54, 55, 2, 21, 6, 1, false⟩,
   ⟨55, 56, 2, 21, 6, 1, false⟩, ⟨28, 29, 1, 20, 7, 1, false⟩, ⟨29, 30, 1, 19, 6, 1, false⟩,
   ⟨30, 31, 1, 18, 7, 0, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 7, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp028_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 21 48 1 48 1 44 2 pcp028_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od21_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od21_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 21
        44 2 48 1) :=
  pcp028_oddSeg 21 44 2 (by decide) 48 1 (by decide)
    pcp028_od21_s0_boxes rfl pcp028_od21_s0_ok

theorem pcp028_od22_s0_0 :
    pcp028_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_1 :
    pcp028_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_2 :
    pcp028_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_3 :
    pcp028_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_4 :
    pcp028_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_5 :
    pcp028_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_6 :
    pcp028_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_7 :
    pcp028_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_8 :
    pcp028_odBoxOk 22
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_9 :
    pcp028_odBoxOk 22
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_10 :
    pcp028_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_11 :
    pcp028_odBoxOk 22
      ⟨117, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_12 :
    pcp028_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_13 :
    pcp028_odBoxOk 22
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_14 :
    pcp028_odBoxOk 22
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_15 :
    pcp028_odBoxOk 22
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_16 :
    pcp028_odBoxOk 22
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_17 :
    pcp028_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_18 :
    pcp028_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_19 :
    pcp028_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_20 :
    pcp028_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_21 :
    pcp028_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_22 :
    pcp028_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_23 :
    pcp028_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_24 :
    pcp028_odBoxOk 22
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_25 :
    pcp028_odBoxOk 22
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_26 :
    pcp028_odBoxOk 22
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_27 :
    pcp028_odBoxOk 22
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp028_od22_s0_28 :
    pcp028_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp028_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 7, 1, true⟩, ⟨93, 95, 4, 25, 8, 4, true⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩, ⟨101, 103, 4, 23, 5, 1, false⟩,
   ⟨103, 105, 4, 23, 5, 1, false⟩, ⟨105, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 7, 0, false⟩,
   ⟨109, 113, 4, 21, 7, 1, false⟩, ⟨113, 117, 4, 20, 6, 1, false⟩, ⟨117, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 125, 4, 18, 5, 1, false⟩, ⟨125, 129, 4, 17, 7, 0, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩,
   ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 3, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp028_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp028_pPos pcp028_pNeg pcp028_pPosCol pcp028_pNegCol
      1030 1034 2705 2720 2000 22 48 1 192 4 92 4 pcp028_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp028_od22_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp028_od22_s0 :
    OnRect 1030 1034 2705 2720 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp028_alpha 48 1 22
        92 4 192 4) :=
  pcp028_oddSeg 22 92 4 (by decide) 192 4 (by decide)
    pcp028_od22_s0_boxes rfl pcp028_od22_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
