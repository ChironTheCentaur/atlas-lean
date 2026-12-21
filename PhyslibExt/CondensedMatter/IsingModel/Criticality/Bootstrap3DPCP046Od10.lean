/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP046Core

/-!
# Parent Odd Continuum Chunk 10 for `[103/200,517/1000]x[351/250,703/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp046_od10_s0_0 :
    pcp046_odBoxOk 10
      ⟨44, 45, 4, 37, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_1 :
    pcp046_odBoxOk 10
      ⟨45, 46, 4, 37, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_2 :
    pcp046_odBoxOk 10
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_3 :
    pcp046_odBoxOk 10
      ⟨93, 95, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_4 :
    pcp046_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_5 :
    pcp046_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_6 :
    pcp046_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_7 :
    pcp046_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_8 :
    pcp046_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_9 :
    pcp046_odBoxOk 10
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_10 :
    pcp046_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_11 :
    pcp046_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_12 :
    pcp046_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_13 :
    pcp046_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_14 :
    pcp046_odBoxOk 10
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_15 :
    pcp046_odBoxOk 10
      ⟨117, 119, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_16 :
    pcp046_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_17 :
    pcp046_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_18 :
    pcp046_odBoxOk 10
      ⟨123, 127, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_19 :
    pcp046_odBoxOk 10
      ⟨127, 131, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_20 :
    pcp046_odBoxOk 10
      ⟨131, 135, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_21 :
    pcp046_odBoxOk 10
      ⟨135, 139, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_22 :
    pcp046_odBoxOk 10
      ⟨139, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_23 :
    pcp046_odBoxOk 10
      ⟨143, 147, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_24 :
    pcp046_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_25 :
    pcp046_odBoxOk 10
      ⟨151, 155, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_26 :
    pcp046_odBoxOk 10
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_27 :
    pcp046_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_28 :
    pcp046_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_29 :
    pcp046_odBoxOk 10
      ⟨167, 175, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_30 :
    pcp046_odBoxOk 10
      ⟨175, 183, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_31 :
    pcp046_odBoxOk 10
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_32 :
    pcp046_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_33 :
    pcp046_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_34 :
    pcp046_odBoxOk 10
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_35 :
    pcp046_odBoxOk 10
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_36 :
    pcp046_odBoxOk 10
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_37 :
    pcp046_odBoxOk 10
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_38 :
    pcp046_odBoxOk 10
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_39 :
    pcp046_odBoxOk 10
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_40 :
    pcp046_odBoxOk 10
      ⟨255, 271, 8, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_41 :
    pcp046_odBoxOk 10
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_42 :
    pcp046_odBoxOk 10
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_43 :
    pcp046_odBoxOk 10
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_44 :
    pcp046_odBoxOk 10
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_45 :
    pcp046_odBoxOk 10
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_46 :
    pcp046_odBoxOk 10
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od10_s0_47 :
    pcp046_odBoxOk 10
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od10_s0_boxes : List OddFastBox :=
  [⟨44, 45, 4, 37, 9, 4, true⟩, ⟨45, 46, 4, 37, 9, 1, true⟩, ⟨92, 93, 8, 37, 6, 1, false⟩,
   ⟨93, 95, 8, 37, 9, 1, false⟩, ⟨95, 97, 8, 37, 7, 1, false⟩, ⟨97, 99, 8, 36, 7, 1, false⟩,
   ⟨99, 101, 8, 36, 7, 1, false⟩, ⟨101, 103, 8, 36, 7, 1, false⟩, ⟨103, 105, 8, 36, 7, 1, false⟩,
   ⟨105, 107, 8, 35, 7, 1, false⟩, ⟨107, 109, 8, 35, 6, 1, false⟩, ⟨109, 111, 8, 35, 6, 1, false⟩,
   ⟨111, 113, 8, 35, 6, 1, false⟩, ⟨113, 115, 8, 34, 6, 1, false⟩, ⟨115, 117, 8, 34, 5, 1, false⟩,
   ⟨117, 119, 8, 34, 5, 1, false⟩, ⟨119, 121, 8, 34, 5, 1, false⟩, ⟨121, 123, 8, 33, 5, 1, false⟩,
   ⟨123, 127, 8, 33, 8, 1, false⟩, ⟨127, 131, 8, 33, 7, 1, false⟩, ⟨131, 135, 8, 32, 6, 1, false⟩,
   ⟨135, 139, 8, 32, 6, 1, false⟩, ⟨139, 143, 8, 31, 5, 1, false⟩, ⟨143, 147, 8, 31, 5, 1, false⟩,
   ⟨147, 151, 8, 30, 5, 1, false⟩, ⟨151, 155, 8, 30, 6, 0, false⟩, ⟨155, 159, 8, 29, 5, 0, false⟩,
   ⟨159, 163, 8, 29, 5, 0, false⟩, ⟨163, 167, 8, 28, 5, 0, false⟩, ⟨167, 175, 8, 28, 7, 1, false⟩,
   ⟨175, 183, 8, 27, 6, 1, false⟩, ⟨183, 191, 8, 26, 6, 0, false⟩, ⟨191, 199, 8, 25, 5, 0, false⟩,
   ⟨199, 207, 8, 24, 5, 0, false⟩, ⟨207, 215, 8, 23, 5, 0, false⟩, ⟨215, 223, 8, 22, 5, 0, false⟩,
   ⟨223, 231, 8, 21, 4, 0, false⟩, ⟨231, 239, 8, 20, 4, 0, false⟩, ⟨239, 247, 8, 19, 4, 0, false⟩,
   ⟨247, 255, 8, 18, 4, 0, false⟩, ⟨255, 271, 8, 17, 7, 0, false⟩, ⟨271, 287, 8, 15, 5, 0, false⟩,
   ⟨287, 303, 8, 13, 5, 0, false⟩, ⟨303, 319, 8, 11, 5, 0, false⟩, ⟨319, 335, 8, 9, 5, 0, false⟩,
   ⟨335, 351, 8, 7, 4, 0, false⟩, ⟨351, 367, 8, 5, 4, 0, false⟩, ⟨367, 384, 8, 3, 3, 0, false⟩]
theorem pcp046_od10_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 10 48 1 384 8 44 4 pcp046_od10_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od10_s0_47 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od10_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 10
        44 4 384 8) :=
  pcp046_oddSeg 10 44 4 (by decide) 384 8 (by decide)
    pcp046_od10_s0_boxes rfl pcp046_od10_s0_ok

theorem pcp046_od11_s0_0 :
    pcp046_odBoxOk 11
      ⟨48, 49, 4, 36, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_1 :
    pcp046_odBoxOk 11
      ⟨49, 50, 4, 36, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_2 :
    pcp046_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_3 :
    pcp046_odBoxOk 11
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_4 :
    pcp046_odBoxOk 11
      ⟨51, 52, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_5 :
    pcp046_odBoxOk 11
      ⟨52, 53, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_6 :
    pcp046_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_7 :
    pcp046_odBoxOk 11
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_8 :
    pcp046_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_9 :
    pcp046_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_10 :
    pcp046_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_11 :
    pcp046_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_12 :
    pcp046_odBoxOk 11
      ⟨59, 61, 4, 34, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_13 :
    pcp046_odBoxOk 11
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_14 :
    pcp046_odBoxOk 11
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_15 :
    pcp046_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_16 :
    pcp046_odBoxOk 11
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_17 :
    pcp046_odBoxOk 11
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_18 :
    pcp046_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_19 :
    pcp046_odBoxOk 11
      ⟨73, 77, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_20 :
    pcp046_odBoxOk 11
      ⟨77, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_21 :
    pcp046_odBoxOk 11
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_22 :
    pcp046_odBoxOk 11
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_23 :
    pcp046_odBoxOk 11
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_24 :
    pcp046_odBoxOk 11
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_25 :
    pcp046_odBoxOk 11
      ⟨97, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_26 :
    pcp046_odBoxOk 11
      ⟨101, 109, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_27 :
    pcp046_odBoxOk 11
      ⟨109, 117, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_28 :
    pcp046_odBoxOk 11
      ⟨117, 125, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_29 :
    pcp046_odBoxOk 11
      ⟨125, 133, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_30 :
    pcp046_odBoxOk 11
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_31 :
    pcp046_odBoxOk 11
      ⟨141, 149, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_32 :
    pcp046_odBoxOk 11
      ⟨149, 157, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_33 :
    pcp046_odBoxOk 11
      ⟨157, 173, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_34 :
    pcp046_odBoxOk 11
      ⟨173, 189, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od11_s0_35 :
    pcp046_odBoxOk 11
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp046_od11_s0_boxes : List OddFastBox :=
  [⟨48, 49, 4, 36, 9, 1, true⟩, ⟨49, 50, 4, 36, 9, 1, true⟩, ⟨100, 101, 8, 36, 6, 1, false⟩,
   ⟨101, 102, 8, 36, 6, 1, false⟩, ⟨51, 52, 4, 36, 9, 1, false⟩, ⟨52, 53, 4, 35, 8, 1, false⟩,
   ⟨53, 54, 4, 35, 7, 1, false⟩, ⟨54, 55, 4, 35, 7, 1, false⟩, ⟨55, 56, 4, 35, 6, 1, false⟩,
   ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩, ⟨58, 59, 4, 34, 6, 1, false⟩,
   ⟨59, 61, 4, 34, 10, 1, false⟩, ⟨61, 63, 4, 33, 7, 1, false⟩, ⟨63, 65, 4, 33, 6, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 0, false⟩, ⟨69, 71, 4, 31, 6, 0, false⟩,
   ⟨71, 73, 4, 31, 5, 0, false⟩, ⟨73, 77, 4, 30, 7, 1, false⟩, ⟨77, 81, 4, 29, 6, 0, false⟩,
   ⟨81, 85, 4, 28, 6, 0, false⟩, ⟨85, 89, 4, 27, 5, 0, false⟩, ⟨89, 93, 4, 26, 5, 0, false⟩,
   ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 4, 0, false⟩, ⟨101, 109, 4, 23, 6, 0, false⟩,
   ⟨109, 117, 4, 21, 6, 0, false⟩, ⟨117, 125, 4, 19, 5, 0, false⟩, ⟨125, 133, 4, 17, 5, 0, false⟩,
   ⟨133, 141, 4, 15, 5, 0, false⟩, ⟨141, 149, 4, 13, 4, 0, false⟩, ⟨149, 157, 4, 11, 4, 0, false⟩,
   ⟨157, 173, 4, 9, 6, 0, false⟩, ⟨173, 189, 4, 5, 5, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp046_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 11 48 1 192 4 48 4 pcp046_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od11_s0_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od11_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 11
        48 4 192 4) :=
  pcp046_oddSeg 11 48 4 (by decide) 192 4 (by decide)
    pcp046_od11_s0_boxes rfl pcp046_od11_s0_ok

theorem pcp046_od12_s0_0 :
    pcp046_odBoxOk 12
      ⟨52, 53, 4, 35, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_1 :
    pcp046_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_2 :
    pcp046_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_3 :
    pcp046_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_4 :
    pcp046_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_5 :
    pcp046_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_6 :
    pcp046_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_7 :
    pcp046_odBoxOk 12
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_8 :
    pcp046_odBoxOk 12
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_9 :
    pcp046_odBoxOk 12
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_10 :
    pcp046_odBoxOk 12
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_11 :
    pcp046_odBoxOk 12
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_12 :
    pcp046_odBoxOk 12
      ⟨32, 33, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_13 :
    pcp046_odBoxOk 12
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_14 :
    pcp046_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_15 :
    pcp046_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_16 :
    pcp046_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_17 :
    pcp046_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_18 :
    pcp046_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_19 :
    pcp046_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_20 :
    pcp046_odBoxOk 12
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_21 :
    pcp046_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_22 :
    pcp046_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_23 :
    pcp046_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_24 :
    pcp046_odBoxOk 12
      ⟨22, 23, 1, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_25 :
    pcp046_odBoxOk 12
      ⟨23, 24, 1, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_26 :
    pcp046_odBoxOk 12
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_27 :
    pcp046_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_28 :
    pcp046_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_29 :
    pcp046_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_30 :
    pcp046_odBoxOk 12
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_31 :
    pcp046_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_32 :
    pcp046_odBoxOk 12
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_33 :
    pcp046_odBoxOk 12
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_34 :
    pcp046_odBoxOk 12
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_35 :
    pcp046_odBoxOk 12
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_36 :
    pcp046_odBoxOk 12
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_37 :
    pcp046_odBoxOk 12
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_38 :
    pcp046_odBoxOk 12
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_39 :
    pcp046_odBoxOk 12
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_40 :
    pcp046_odBoxOk 12
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od12_s0_41 :
    pcp046_odBoxOk 12
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 9, 1, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 6, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩,
   ⟨58, 59, 4, 34, 6, 1, false⟩, ⟨59, 60, 4, 34, 5, 1, false⟩, ⟨60, 61, 4, 33, 5, 1, false⟩,
   ⟨61, 62, 4, 33, 5, 1, false⟩, ⟨62, 63, 4, 33, 5, 1, false⟩, ⟨63, 64, 4, 33, 5, 1, false⟩,
   ⟨32, 33, 2, 32, 8, 1, false⟩, ⟨33, 34, 2, 32, 7, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 5, 1, false⟩, ⟨37, 38, 2, 30, 5, 1, false⟩,
   ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 6, 0, false⟩,
   ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩, ⟨43, 44, 2, 27, 5, 0, false⟩,
   ⟨22, 23, 1, 26, 7, 1, false⟩, ⟨23, 24, 1, 25, 6, 1, false⟩, ⟨24, 25, 1, 24, 6, 0, false⟩,
   ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 4, 0, false⟩,
   ⟨31, 32, 1, 17, 4, 0, false⟩, ⟨32, 33, 1, 16, 4, 0, false⟩, ⟨33, 35, 1, 15, 7, 0, false⟩,
   ⟨35, 37, 1, 13, 5, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp046_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 12 48 1 48 1 52 4 pcp046_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od12_s0_41 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od12_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 12
        52 4 48 1) :=
  pcp046_oddSeg 12 52 4 (by decide) 48 1 (by decide)
    pcp046_od12_s0_boxes rfl pcp046_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
