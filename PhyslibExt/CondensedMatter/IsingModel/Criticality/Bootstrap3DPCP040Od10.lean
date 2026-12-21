/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP040Core

/-!
# Parent Odd Continuum Chunk 10 for `[1027/2000,103/200]x[101/80,509/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp040_od10_s0_0 :
    pcp040_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_1 :
    pcp040_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_2 :
    pcp040_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_3 :
    pcp040_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_4 :
    pcp040_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_5 :
    pcp040_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_6 :
    pcp040_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_7 :
    pcp040_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_8 :
    pcp040_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_9 :
    pcp040_odBoxOk 10
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_10 :
    pcp040_odBoxOk 10
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_11 :
    pcp040_odBoxOk 10
      ⟨99, 101, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_12 :
    pcp040_odBoxOk 10
      ⟨101, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_13 :
    pcp040_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_14 :
    pcp040_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_15 :
    pcp040_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_16 :
    pcp040_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_17 :
    pcp040_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_18 :
    pcp040_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_19 :
    pcp040_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_20 :
    pcp040_odBoxOk 10
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_21 :
    pcp040_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_22 :
    pcp040_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_23 :
    pcp040_odBoxOk 10
      ⟨123, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_24 :
    pcp040_odBoxOk 10
      ⟨127, 131, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_25 :
    pcp040_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_26 :
    pcp040_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_27 :
    pcp040_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_28 :
    pcp040_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_29 :
    pcp040_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_30 :
    pcp040_odBoxOk 10
      ⟨151, 155, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_31 :
    pcp040_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_32 :
    pcp040_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_33 :
    pcp040_odBoxOk 10
      ⟨163, 171, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_34 :
    pcp040_odBoxOk 10
      ⟨171, 179, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_35 :
    pcp040_odBoxOk 10
      ⟨179, 187, 8, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_36 :
    pcp040_odBoxOk 10
      ⟨187, 195, 8, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_37 :
    pcp040_odBoxOk 10
      ⟨195, 203, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_38 :
    pcp040_odBoxOk 10
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_39 :
    pcp040_odBoxOk 10
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_40 :
    pcp040_odBoxOk 10
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_41 :
    pcp040_odBoxOk 10
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_42 :
    pcp040_odBoxOk 10
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_43 :
    pcp040_odBoxOk 10
      ⟨243, 259, 8, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_44 :
    pcp040_odBoxOk 10
      ⟨259, 275, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_45 :
    pcp040_odBoxOk 10
      ⟨275, 291, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_46 :
    pcp040_odBoxOk 10
      ⟨291, 307, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_47 :
    pcp040_odBoxOk 10
      ⟨307, 323, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_48 :
    pcp040_odBoxOk 10
      ⟨323, 339, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_49 :
    pcp040_odBoxOk 10
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_50 :
    pcp040_odBoxOk 10
      ⟨710, 739, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od10_s0_51 :
    pcp040_odBoxOk 10
      ⟨739, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp040_od10_s0_boxes : List OddFastBox :=
  [⟨88, 89, 8, 37, 7, 1, true⟩, ⟨89, 90, 8, 37, 7, 1, true⟩, ⟨90, 91, 8, 37, 7, 1, true⟩,
   ⟨91, 92, 8, 37, 7, 1, true⟩, ⟨92, 93, 8, 37, 7, 1, false⟩, ⟨93, 94, 8, 37, 7, 1, false⟩,
   ⟨94, 95, 8, 37, 7, 1, false⟩, ⟨95, 96, 8, 37, 7, 1, false⟩, ⟨96, 97, 8, 36, 7, 1, false⟩,
   ⟨97, 98, 8, 36, 6, 1, false⟩, ⟨98, 99, 8, 36, 6, 1, false⟩, ⟨99, 101, 8, 36, 10, 1, false⟩,
   ⟨101, 103, 8, 36, 8, 1, false⟩, ⟨103, 105, 8, 36, 7, 1, false⟩, ⟨105, 107, 8, 35, 7, 1, false⟩,
   ⟨107, 109, 8, 35, 7, 1, false⟩, ⟨109, 111, 8, 35, 7, 1, false⟩, ⟨111, 113, 8, 35, 6, 1, false⟩,
   ⟨113, 115, 8, 34, 6, 1, false⟩, ⟨115, 117, 8, 34, 6, 1, false⟩, ⟨117, 119, 8, 34, 5, 1, false⟩,
   ⟨119, 121, 8, 34, 5, 1, false⟩, ⟨121, 123, 8, 33, 5, 1, false⟩, ⟨123, 127, 8, 33, 9, 1, false⟩,
   ⟨127, 131, 8, 33, 7, 1, false⟩, ⟨131, 135, 8, 32, 6, 1, false⟩, ⟨135, 139, 8, 32, 6, 1, false⟩,
   ⟨139, 143, 8, 31, 5, 1, false⟩, ⟨143, 147, 8, 31, 5, 1, false⟩, ⟨147, 151, 8, 30, 5, 1, false⟩,
   ⟨151, 155, 8, 30, 5, 1, false⟩, ⟨155, 159, 8, 29, 5, 1, false⟩, ⟨159, 163, 8, 29, 5, 1, false⟩,
   ⟨163, 171, 8, 28, 7, 1, false⟩, ⟨171, 179, 8, 27, 6, 1, false⟩, ⟨179, 187, 8, 26, 5, 1, false⟩,
   ⟨187, 195, 8, 25, 5, 1, false⟩, ⟨195, 203, 8, 24, 6, 0, false⟩, ⟨203, 211, 8, 23, 5, 0, false⟩,
   ⟨211, 219, 8, 22, 5, 0, false⟩, ⟨219, 227, 8, 21, 5, 0, false⟩, ⟨227, 235, 8, 20, 5, 0, false⟩,
   ⟨235, 243, 8, 19, 4, 0, false⟩, ⟨243, 259, 8, 18, 6, 1, false⟩, ⟨259, 275, 8, 16, 6, 0, false⟩,
   ⟨275, 291, 8, 14, 5, 0, false⟩, ⟨291, 307, 8, 12, 5, 0, false⟩, ⟨307, 323, 8, 10, 5, 0, false⟩,
   ⟨323, 339, 8, 8, 5, 0, false⟩, ⟨339, 355, 8, 6, 4, 0, false⟩, ⟨710, 739, 16, 4, 3, 0, false⟩,
   ⟨739, 768, 16, 2, 2, 0, false⟩]
theorem pcp040_od10_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 10 48 1 768 16 88 8 pcp040_od10_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od10_s0_51 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od10_s0 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 10
        88 8 768 16) :=
  pcp040_oddSeg 10 88 8 (by decide) 768 16 (by decide)
    pcp040_od10_s0_boxes rfl pcp040_od10_s0_ok

theorem pcp040_od11_s0_0 :
    pcp040_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_1 :
    pcp040_odBoxOk 11
      ⟨49, 50, 4, 36, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_2 :
    pcp040_odBoxOk 11
      ⟨50, 51, 4, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_3 :
    pcp040_odBoxOk 11
      ⟨51, 52, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_4 :
    pcp040_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_5 :
    pcp040_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_6 :
    pcp040_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_7 :
    pcp040_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_8 :
    pcp040_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_9 :
    pcp040_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_10 :
    pcp040_odBoxOk 11
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_11 :
    pcp040_odBoxOk 11
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_12 :
    pcp040_odBoxOk 11
      ⟨30, 31, 2, 33, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_13 :
    pcp040_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_14 :
    pcp040_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_15 :
    pcp040_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_16 :
    pcp040_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_17 :
    pcp040_odBoxOk 11
      ⟨35, 36, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_18 :
    pcp040_odBoxOk 11
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_19 :
    pcp040_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_20 :
    pcp040_odBoxOk 11
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_21 :
    pcp040_odBoxOk 11
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_22 :
    pcp040_odBoxOk 11
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_23 :
    pcp040_odBoxOk 11
      ⟨41, 43, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_24 :
    pcp040_odBoxOk 11
      ⟨43, 45, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_25 :
    pcp040_odBoxOk 11
      ⟨45, 47, 2, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_26 :
    pcp040_odBoxOk 11
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_27 :
    pcp040_odBoxOk 11
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_28 :
    pcp040_odBoxOk 11
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_29 :
    pcp040_odBoxOk 11
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_30 :
    pcp040_odBoxOk 11
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_31 :
    pcp040_odBoxOk 11
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_32 :
    pcp040_odBoxOk 11
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_33 :
    pcp040_odBoxOk 11
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_34 :
    pcp040_odBoxOk 11
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_35 :
    pcp040_odBoxOk 11
      ⟨65, 69, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_36 :
    pcp040_odBoxOk 11
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_37 :
    pcp040_odBoxOk 11
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_38 :
    pcp040_odBoxOk 11
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_39 :
    pcp040_odBoxOk 11
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_40 :
    pcp040_odBoxOk 11
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_41 :
    pcp040_odBoxOk 11
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp040_od11_s0_42 :
    pcp040_odBoxOk 11
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp040_od11_s0_boxes : List OddFastBox :=
  [⟨48, 49, 4, 36, 8, 4, true⟩, ⟨49, 50, 4, 36, 10, 1, true⟩, ⟨50, 51, 4, 36, 10, 1, false⟩,
   ⟨51, 52, 4, 36, 8, 1, false⟩, ⟨52, 53, 4, 35, 7, 1, false⟩, ⟨53, 54, 4, 35, 7, 1, false⟩,
   ⟨54, 55, 4, 35, 6, 1, false⟩, ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩,
   ⟨57, 58, 4, 34, 6, 1, false⟩, ⟨58, 59, 4, 34, 5, 1, false⟩, ⟨59, 60, 4, 34, 5, 1, false⟩,
   ⟨30, 31, 2, 33, 9, 1, false⟩, ⟨31, 32, 2, 33, 7, 1, false⟩, ⟨32, 33, 2, 32, 6, 1, false⟩,
   ⟨33, 34, 2, 32, 6, 1, false⟩, ⟨34, 35, 2, 31, 5, 1, false⟩, ⟨35, 36, 2, 31, 5, 1, false⟩,
   ⟨36, 37, 2, 30, 5, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩, ⟨38, 39, 2, 29, 5, 1, false⟩,
   ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨40, 41, 2, 28, 5, 0, false⟩, ⟨41, 43, 2, 28, 7, 1, false⟩,
   ⟨43, 45, 2, 27, 6, 1, false⟩, ⟨45, 47, 2, 26, 8, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 5, 0, false⟩, ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩,
   ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 4, 0, false⟩,
   ⟨61, 63, 2, 18, 4, 0, false⟩, ⟨63, 65, 2, 17, 4, 0, false⟩, ⟨65, 69, 2, 16, 7, 1, false⟩,
   ⟨69, 73, 2, 14, 6, 0, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 4, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp040_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp040_pPos pcp040_pNeg pcp040_pPosCol pcp040_pNegCol
      1027 1030 2525 2545 2000 11 48 1 192 4 48 4 pcp040_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp040_od11_s0_42 <|
  checkOddSegFast_nil (by decide)

theorem pcp040_od11_s0 :
    OnRect 1027 1030 2525 2545 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp040_alpha 48 1 11
        48 4 192 4) :=
  pcp040_oddSeg 11 48 4 (by decide) 192 4 (by decide)
    pcp040_od11_s0_boxes rfl pcp040_od11_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
