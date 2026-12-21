/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP036Core

/-!
# Parent Odd Continuum Chunk 10 for `[103/200,517/1000]x[176/125,141/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp036_od10_s0_0 :
    pcp036_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_1 :
    pcp036_odBoxOk 10
      ⟨89, 91, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_2 :
    pcp036_odBoxOk 10
      ⟨91, 93, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_3 :
    pcp036_odBoxOk 10
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_4 :
    pcp036_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_5 :
    pcp036_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_6 :
    pcp036_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_7 :
    pcp036_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_8 :
    pcp036_odBoxOk 10
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_9 :
    pcp036_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_10 :
    pcp036_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_11 :
    pcp036_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_12 :
    pcp036_odBoxOk 10
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_13 :
    pcp036_odBoxOk 10
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_14 :
    pcp036_odBoxOk 10
      ⟨115, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_15 :
    pcp036_odBoxOk 10
      ⟨119, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_16 :
    pcp036_odBoxOk 10
      ⟨123, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_17 :
    pcp036_odBoxOk 10
      ⟨127, 131, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_18 :
    pcp036_odBoxOk 10
      ⟨131, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_19 :
    pcp036_odBoxOk 10
      ⟨135, 139, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_20 :
    pcp036_odBoxOk 10
      ⟨139, 143, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_21 :
    pcp036_odBoxOk 10
      ⟨143, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_22 :
    pcp036_odBoxOk 10
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_23 :
    pcp036_odBoxOk 10
      ⟨151, 159, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_24 :
    pcp036_odBoxOk 10
      ⟨159, 167, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_25 :
    pcp036_odBoxOk 10
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_26 :
    pcp036_odBoxOk 10
      ⟨175, 183, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_27 :
    pcp036_odBoxOk 10
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_28 :
    pcp036_odBoxOk 10
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_29 :
    pcp036_odBoxOk 10
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_30 :
    pcp036_odBoxOk 10
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_31 :
    pcp036_odBoxOk 10
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_32 :
    pcp036_odBoxOk 10
      ⟨223, 239, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_33 :
    pcp036_odBoxOk 10
      ⟨239, 255, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_34 :
    pcp036_odBoxOk 10
      ⟨255, 271, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_35 :
    pcp036_odBoxOk 10
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_36 :
    pcp036_odBoxOk 10
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_37 :
    pcp036_odBoxOk 10
      ⟨303, 319, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_38 :
    pcp036_odBoxOk 10
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_39 :
    pcp036_odBoxOk 10
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_40 :
    pcp036_odBoxOk 10
      ⟨351, 383, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od10_s0_41 :
    pcp036_odBoxOk 10
      ⟨383, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp036_od10_s0_boxes : List OddFastBox :=
  [⟨88, 89, 8, 37, 8, 1, true⟩, ⟨89, 91, 8, 37, 9, 1, true⟩, ⟨91, 93, 8, 37, 7, 1, true⟩,
   ⟨93, 95, 8, 37, 8, 1, false⟩, ⟨95, 97, 8, 37, 7, 1, false⟩, ⟨97, 99, 8, 36, 7, 1, false⟩,
   ⟨99, 101, 8, 36, 7, 1, false⟩, ⟨101, 103, 8, 36, 7, 1, false⟩, ⟨103, 105, 8, 36, 6, 1, false⟩,
   ⟨105, 107, 8, 35, 6, 1, false⟩, ⟨107, 109, 8, 35, 6, 1, false⟩, ⟨109, 111, 8, 35, 6, 1, false⟩,
   ⟨111, 113, 8, 35, 5, 1, false⟩, ⟨113, 115, 8, 34, 5, 1, false⟩, ⟨115, 119, 8, 34, 8, 1, false⟩,
   ⟨119, 123, 8, 34, 7, 1, false⟩, ⟨123, 127, 8, 33, 6, 1, false⟩, ⟨127, 131, 8, 33, 6, 1, false⟩,
   ⟨131, 135, 8, 32, 5, 1, false⟩, ⟨135, 139, 8, 32, 5, 1, false⟩, ⟨139, 143, 8, 31, 7, 0, false⟩,
   ⟨143, 147, 8, 31, 6, 0, false⟩, ⟨147, 151, 8, 30, 5, 0, false⟩, ⟨151, 159, 8, 30, 7, 1, false⟩,
   ⟨159, 167, 8, 29, 6, 1, false⟩, ⟨167, 175, 8, 28, 6, 0, false⟩, ⟨175, 183, 8, 27, 5, 0, false⟩,
   ⟨183, 191, 8, 26, 5, 0, false⟩, ⟨191, 199, 8, 25, 5, 0, false⟩, ⟨199, 207, 8, 24, 5, 0, false⟩,
   ⟨207, 215, 8, 23, 4, 0, false⟩, ⟨215, 223, 8, 22, 4, 0, false⟩, ⟨223, 239, 8, 21, 7, 0, false⟩,
   ⟨239, 255, 8, 19, 6, 0, false⟩, ⟨255, 271, 8, 17, 5, 0, false⟩, ⟨271, 287, 8, 15, 5, 0, false⟩,
   ⟨287, 303, 8, 13, 5, 0, false⟩, ⟨303, 319, 8, 11, 4, 0, false⟩, ⟨319, 335, 8, 9, 4, 0, false⟩,
   ⟨335, 351, 8, 7, 4, 0, false⟩, ⟨351, 383, 8, 5, 5, 0, false⟩, ⟨383, 384, 8, 1, 1, 0, false⟩]
theorem pcp036_od10_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 10 48 1 384 8 88 8 pcp036_od10_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od10_s0_41 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od10_s0 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 10
        88 8 384 8) :=
  pcp036_oddSeg 10 88 8 (by decide) 384 8 (by decide)
    pcp036_od10_s0_boxes rfl pcp036_od10_s0_ok

theorem pcp036_od11_s0_0 :
    pcp036_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_1 :
    pcp036_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_2 :
    pcp036_odBoxOk 11
      ⟨50, 51, 4, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_3 :
    pcp036_odBoxOk 11
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_4 :
    pcp036_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_5 :
    pcp036_odBoxOk 11
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_6 :
    pcp036_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_7 :
    pcp036_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_8 :
    pcp036_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_9 :
    pcp036_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_10 :
    pcp036_odBoxOk 11
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_11 :
    pcp036_odBoxOk 11
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_12 :
    pcp036_odBoxOk 11
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_13 :
    pcp036_odBoxOk 11
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_14 :
    pcp036_odBoxOk 11
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_15 :
    pcp036_odBoxOk 11
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_16 :
    pcp036_odBoxOk 11
      ⟨34, 35, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_17 :
    pcp036_odBoxOk 11
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_18 :
    pcp036_odBoxOk 11
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_19 :
    pcp036_odBoxOk 11
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_20 :
    pcp036_odBoxOk 11
      ⟨19, 20, 1, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_21 :
    pcp036_odBoxOk 11
      ⟨20, 21, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_22 :
    pcp036_odBoxOk 11
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_23 :
    pcp036_odBoxOk 11
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_24 :
    pcp036_odBoxOk 11
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_25 :
    pcp036_odBoxOk 11
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_26 :
    pcp036_odBoxOk 11
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_27 :
    pcp036_odBoxOk 11
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_28 :
    pcp036_odBoxOk 11
      ⟨27, 29, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_29 :
    pcp036_odBoxOk 11
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_30 :
    pcp036_odBoxOk 11
      ⟨31, 33, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_31 :
    pcp036_odBoxOk 11
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_32 :
    pcp036_odBoxOk 11
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_33 :
    pcp036_odBoxOk 11
      ⟨37, 39, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_34 :
    pcp036_odBoxOk 11
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_35 :
    pcp036_odBoxOk 11
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_36 :
    pcp036_odBoxOk 11
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od11_s0_37 :
    pcp036_odBoxOk 11
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp036_od11_s0_boxes : List OddFastBox :=
  [⟨48, 49, 4, 36, 8, 1, true⟩, ⟨49, 50, 4, 36, 8, 1, true⟩, ⟨50, 51, 4, 36, 10, 1, false⟩,
   ⟨51, 52, 4, 36, 7, 1, false⟩, ⟨52, 53, 4, 35, 7, 1, false⟩, ⟨53, 54, 4, 35, 7, 1, false⟩,
   ⟨54, 55, 4, 35, 6, 1, false⟩, ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩,
   ⟨57, 58, 4, 34, 6, 1, false⟩, ⟨58, 59, 4, 34, 6, 1, false⟩, ⟨59, 60, 4, 34, 6, 1, false⟩,
   ⟨30, 31, 2, 33, 8, 1, false⟩, ⟨31, 32, 2, 33, 7, 1, false⟩, ⟨32, 33, 2, 32, 6, 1, false⟩,
   ⟨33, 34, 2, 32, 6, 1, false⟩, ⟨34, 35, 2, 31, 5, 1, false⟩, ⟨35, 36, 2, 31, 6, 0, false⟩,
   ⟨36, 37, 2, 30, 6, 0, false⟩, ⟨37, 38, 2, 30, 5, 0, false⟩, ⟨19, 20, 1, 29, 8, 1, false⟩,
   ⟨20, 21, 1, 28, 7, 0, false⟩, ⟨21, 22, 1, 27, 6, 0, false⟩, ⟨22, 23, 1, 26, 5, 0, false⟩,
   ⟨23, 24, 1, 25, 5, 0, false⟩, ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 4, 0, false⟩,
   ⟨26, 27, 1, 22, 4, 0, false⟩, ⟨27, 29, 1, 21, 7, 1, false⟩, ⟨29, 31, 1, 19, 6, 0, false⟩,
   ⟨31, 33, 1, 17, 5, 0, false⟩, ⟨33, 35, 1, 15, 5, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 4, 0, false⟩, ⟨39, 41, 1, 9, 4, 0, false⟩, ⟨41, 43, 1, 7, 4, 0, false⟩,
   ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp036_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 11 48 1 48 1 48 4 pcp036_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od11_s0_37 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od11_s0 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 11
        48 4 48 1) :=
  pcp036_oddSeg 11 48 4 (by decide) 48 1 (by decide)
    pcp036_od11_s0_boxes rfl pcp036_od11_s0_ok

theorem pcp036_od12_s0_0 :
    pcp036_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_1 :
    pcp036_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_2 :
    pcp036_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_3 :
    pcp036_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_4 :
    pcp036_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_5 :
    pcp036_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_6 :
    pcp036_odBoxOk 12
      ⟨29, 30, 2, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_7 :
    pcp036_odBoxOk 12
      ⟨30, 31, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_8 :
    pcp036_odBoxOk 12
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_9 :
    pcp036_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_10 :
    pcp036_odBoxOk 12
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_11 :
    pcp036_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_12 :
    pcp036_odBoxOk 12
      ⟨35, 36, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_13 :
    pcp036_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_14 :
    pcp036_odBoxOk 12
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_15 :
    pcp036_odBoxOk 12
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_16 :
    pcp036_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_17 :
    pcp036_odBoxOk 12
      ⟨20, 21, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_18 :
    pcp036_odBoxOk 12
      ⟨21, 22, 1, 27, 15, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_19 :
    pcp036_odBoxOk 12
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_20 :
    pcp036_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_21 :
    pcp036_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_22 :
    pcp036_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_23 :
    pcp036_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_24 :
    pcp036_odBoxOk 12
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_25 :
    pcp036_odBoxOk 12
      ⟨28, 30, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_26 :
    pcp036_odBoxOk 12
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_27 :
    pcp036_odBoxOk 12
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_28 :
    pcp036_odBoxOk 12
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_29 :
    pcp036_odBoxOk 12
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_30 :
    pcp036_odBoxOk 12
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_31 :
    pcp036_odBoxOk 12
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_32 :
    pcp036_odBoxOk 12
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od12_s0_33 :
    pcp036_odBoxOk 12
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp036_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 6, 1, true⟩, ⟨54, 55, 4, 35, 6, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩,
   ⟨29, 30, 2, 34, 9, 1, false⟩, ⟨30, 31, 2, 33, 7, 1, false⟩, ⟨31, 32, 2, 33, 7, 1, false⟩,
   ⟨32, 33, 2, 32, 6, 1, false⟩, ⟨33, 34, 2, 32, 6, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩,
   ⟨35, 36, 2, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 5, 1, false⟩, ⟨37, 38, 2, 30, 7, 0, false⟩,
   ⟨38, 39, 2, 29, 6, 0, false⟩, ⟨39, 40, 2, 29, 5, 0, false⟩, ⟨20, 21, 1, 28, 7, 1, false⟩,
   ⟨21, 22, 1, 27, 15, 0, false⟩, ⟨22, 23, 1, 26, 6, 0, false⟩, ⟨23, 24, 1, 25, 5, 0, false⟩,
   ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 4, 0, false⟩, ⟨28, 30, 1, 20, 7, 1, false⟩, ⟨30, 32, 1, 18, 6, 0, false⟩,
   ⟨32, 34, 1, 16, 5, 0, false⟩, ⟨34, 36, 1, 14, 5, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 4, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩,
   ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp036_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 12 48 1 48 1 52 4 pcp036_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od12_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od12_s0 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 12
        52 4 48 1) :=
  pcp036_oddSeg 12 52 4 (by decide) 48 1 (by decide)
    pcp036_od12_s0_boxes rfl pcp036_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
