/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP030Core

/-!
# Parent Odd Continuum Chunk 10 for `[103/200,517/1000]x[703/500,176/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp030_od10_s0_0 :
    pcp030_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_1 :
    pcp030_odBoxOk 10
      ⟨89, 91, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_2 :
    pcp030_odBoxOk 10
      ⟨91, 93, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_3 :
    pcp030_odBoxOk 10
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_4 :
    pcp030_odBoxOk 10
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_5 :
    pcp030_odBoxOk 10
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_6 :
    pcp030_odBoxOk 10
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_7 :
    pcp030_odBoxOk 10
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_8 :
    pcp030_odBoxOk 10
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_9 :
    pcp030_odBoxOk 10
      ⟨105, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_10 :
    pcp030_odBoxOk 10
      ⟨107, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_11 :
    pcp030_odBoxOk 10
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_12 :
    pcp030_odBoxOk 10
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_13 :
    pcp030_odBoxOk 10
      ⟨113, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_14 :
    pcp030_odBoxOk 10
      ⟨115, 117, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_15 :
    pcp030_odBoxOk 10
      ⟨117, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_16 :
    pcp030_odBoxOk 10
      ⟨121, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_17 :
    pcp030_odBoxOk 10
      ⟨125, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_18 :
    pcp030_odBoxOk 10
      ⟨129, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_19 :
    pcp030_odBoxOk 10
      ⟨133, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_20 :
    pcp030_odBoxOk 10
      ⟨137, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_21 :
    pcp030_odBoxOk 10
      ⟨141, 145, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_22 :
    pcp030_odBoxOk 10
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_23 :
    pcp030_odBoxOk 10
      ⟨149, 157, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_24 :
    pcp030_odBoxOk 10
      ⟨157, 165, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_25 :
    pcp030_odBoxOk 10
      ⟨165, 173, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_26 :
    pcp030_odBoxOk 10
      ⟨173, 181, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_27 :
    pcp030_odBoxOk 10
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_28 :
    pcp030_odBoxOk 10
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_29 :
    pcp030_odBoxOk 10
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_30 :
    pcp030_odBoxOk 10
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_31 :
    pcp030_odBoxOk 10
      ⟨213, 229, 8, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_32 :
    pcp030_odBoxOk 10
      ⟨229, 245, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_33 :
    pcp030_odBoxOk 10
      ⟨245, 261, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_34 :
    pcp030_odBoxOk 10
      ⟨261, 277, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_35 :
    pcp030_odBoxOk 10
      ⟨277, 293, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_36 :
    pcp030_odBoxOk 10
      ⟨293, 309, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_37 :
    pcp030_odBoxOk 10
      ⟨309, 325, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_38 :
    pcp030_odBoxOk 10
      ⟨325, 341, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_39 :
    pcp030_odBoxOk 10
      ⟨341, 373, 8, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od10_s0_40 :
    pcp030_odBoxOk 10
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp030_od10_s0_boxes : List OddFastBox :=
  [⟨88, 89, 8, 37, 7, 1, true⟩, ⟨89, 91, 8, 37, 9, 1, true⟩, ⟨91, 93, 8, 37, 7, 1, true⟩,
   ⟨93, 95, 8, 37, 8, 1, false⟩, ⟨95, 97, 8, 37, 7, 1, false⟩, ⟨97, 99, 8, 36, 7, 1, false⟩,
   ⟨99, 101, 8, 36, 7, 1, false⟩, ⟨101, 103, 8, 36, 7, 1, false⟩, ⟨103, 105, 8, 36, 7, 1, false⟩,
   ⟨105, 107, 8, 35, 6, 1, false⟩, ⟨107, 109, 8, 35, 6, 1, false⟩, ⟨109, 111, 8, 35, 6, 1, false⟩,
   ⟨111, 113, 8, 35, 6, 1, false⟩, ⟨113, 115, 8, 34, 5, 1, false⟩, ⟨115, 117, 8, 34, 5, 1, false⟩,
   ⟨117, 121, 8, 34, 7, 1, false⟩, ⟨121, 125, 8, 33, 7, 1, false⟩, ⟨125, 129, 8, 33, 6, 1, false⟩,
   ⟨129, 133, 8, 32, 6, 1, false⟩, ⟨133, 137, 8, 32, 5, 1, false⟩, ⟨137, 141, 8, 31, 5, 1, false⟩,
   ⟨141, 145, 8, 31, 7, 0, false⟩, ⟨145, 149, 8, 30, 6, 0, false⟩, ⟨149, 157, 8, 30, 8, 1, false⟩,
   ⟨157, 165, 8, 29, 6, 1, false⟩, ⟨165, 173, 8, 28, 6, 0, false⟩, ⟨173, 181, 8, 27, 6, 0, false⟩,
   ⟨181, 189, 8, 26, 5, 0, false⟩, ⟨189, 197, 8, 25, 5, 0, false⟩, ⟨197, 205, 8, 24, 5, 0, false⟩,
   ⟨205, 213, 8, 23, 5, 0, false⟩, ⟨213, 229, 8, 22, 7, 1, false⟩, ⟨229, 245, 8, 20, 6, 0, false⟩,
   ⟨245, 261, 8, 18, 5, 0, false⟩, ⟨261, 277, 8, 16, 5, 0, false⟩, ⟨277, 293, 8, 14, 5, 0, false⟩,
   ⟨293, 309, 8, 12, 5, 0, false⟩, ⟨309, 325, 8, 10, 4, 0, false⟩, ⟨325, 341, 8, 8, 4, 0, false⟩,
   ⟨341, 373, 8, 6, 6, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp030_od10_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 10 48 1 384 8 88 8 pcp030_od10_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od10_s0_40 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od10_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 10
        88 8 384 8) :=
  pcp030_oddSeg 10 88 8 (by decide) 384 8 (by decide)
    pcp030_od10_s0_boxes rfl pcp030_od10_s0_ok

theorem pcp030_od11_s0_0 :
    pcp030_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_1 :
    pcp030_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_2 :
    pcp030_odBoxOk 11
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_3 :
    pcp030_odBoxOk 11
      ⟨101, 103, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_4 :
    pcp030_odBoxOk 11
      ⟨103, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_5 :
    pcp030_odBoxOk 11
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_6 :
    pcp030_odBoxOk 11
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_7 :
    pcp030_odBoxOk 11
      ⟨109, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_8 :
    pcp030_odBoxOk 11
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_9 :
    pcp030_odBoxOk 11
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_10 :
    pcp030_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_11 :
    pcp030_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_12 :
    pcp030_odBoxOk 11
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_13 :
    pcp030_odBoxOk 11
      ⟨121, 125, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_14 :
    pcp030_odBoxOk 11
      ⟨125, 129, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_15 :
    pcp030_odBoxOk 11
      ⟨129, 133, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_16 :
    pcp030_odBoxOk 11
      ⟨133, 137, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_17 :
    pcp030_odBoxOk 11
      ⟨137, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_18 :
    pcp030_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_19 :
    pcp030_odBoxOk 11
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_20 :
    pcp030_odBoxOk 11
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_21 :
    pcp030_odBoxOk 11
      ⟨153, 161, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_22 :
    pcp030_odBoxOk 11
      ⟨161, 169, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_23 :
    pcp030_odBoxOk 11
      ⟨169, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_24 :
    pcp030_odBoxOk 11
      ⟨177, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_25 :
    pcp030_odBoxOk 11
      ⟨185, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_26 :
    pcp030_odBoxOk 11
      ⟨193, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_27 :
    pcp030_odBoxOk 11
      ⟨201, 209, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_28 :
    pcp030_odBoxOk 11
      ⟨209, 217, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_29 :
    pcp030_odBoxOk 11
      ⟨217, 225, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_30 :
    pcp030_odBoxOk 11
      ⟨225, 241, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_31 :
    pcp030_odBoxOk 11
      ⟨241, 257, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_32 :
    pcp030_odBoxOk 11
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_33 :
    pcp030_odBoxOk 11
      ⟨273, 289, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_34 :
    pcp030_odBoxOk 11
      ⟨289, 305, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_35 :
    pcp030_odBoxOk 11
      ⟨305, 321, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_36 :
    pcp030_odBoxOk 11
      ⟨321, 337, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_37 :
    pcp030_odBoxOk 11
      ⟨337, 353, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od11_s0_38 :
    pcp030_odBoxOk 11
      ⟨353, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp030_od11_s0_boxes : List OddFastBox :=
  [⟨48, 49, 4, 36, 8, 1, true⟩, ⟨49, 50, 4, 36, 8, 1, true⟩, ⟨100, 101, 8, 36, 6, 1, false⟩,
   ⟨101, 103, 8, 36, 8, 1, false⟩, ⟨103, 105, 8, 36, 8, 1, false⟩, ⟨105, 107, 8, 35, 7, 1, false⟩,
   ⟨107, 109, 8, 35, 7, 1, false⟩, ⟨109, 111, 8, 35, 6, 1, false⟩, ⟨111, 113, 8, 35, 6, 1, false⟩,
   ⟨113, 115, 8, 34, 6, 1, false⟩, ⟨115, 117, 8, 34, 6, 1, false⟩, ⟨117, 119, 8, 34, 6, 1, false⟩,
   ⟨119, 121, 8, 34, 5, 1, false⟩, ⟨121, 125, 8, 33, 8, 1, false⟩, ⟨125, 129, 8, 33, 7, 1, false⟩,
   ⟨129, 133, 8, 32, 6, 1, false⟩, ⟨133, 137, 8, 32, 6, 1, false⟩, ⟨137, 141, 8, 31, 7, 0, false⟩,
   ⟨141, 145, 8, 31, 6, 0, false⟩, ⟨145, 149, 8, 30, 5, 0, false⟩, ⟨149, 153, 8, 30, 5, 0, false⟩,
   ⟨153, 161, 8, 29, 8, 1, false⟩, ⟨161, 169, 8, 28, 7, 0, false⟩, ⟨169, 177, 8, 27, 6, 0, false⟩,
   ⟨177, 185, 8, 26, 5, 0, false⟩, ⟨185, 193, 8, 25, 5, 0, false⟩, ⟨193, 201, 8, 24, 5, 0, false⟩,
   ⟨201, 209, 8, 23, 4, 0, false⟩, ⟨209, 217, 8, 22, 4, 0, false⟩, ⟨217, 225, 8, 21, 4, 0, false⟩,
   ⟨225, 241, 8, 20, 7, 0, false⟩, ⟨241, 257, 8, 18, 6, 0, false⟩, ⟨257, 273, 8, 16, 5, 0, false⟩,
   ⟨273, 289, 8, 14, 5, 0, false⟩, ⟨289, 305, 8, 12, 5, 0, false⟩, ⟨305, 321, 8, 10, 4, 0, false⟩,
   ⟨321, 337, 8, 8, 4, 0, false⟩, ⟨337, 353, 8, 6, 4, 0, false⟩, ⟨353, 384, 8, 4, 4, 0, false⟩]
theorem pcp030_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 11 48 1 384 8 48 4 pcp030_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od11_s0_38 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od11_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 11
        48 4 384 8) :=
  pcp030_oddSeg 11 48 4 (by decide) 384 8 (by decide)
    pcp030_od11_s0_boxes rfl pcp030_od11_s0_ok

theorem pcp030_od12_s0_0 :
    pcp030_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_1 :
    pcp030_odBoxOk 12
      ⟨53, 54, 4, 35, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_2 :
    pcp030_odBoxOk 12
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_3 :
    pcp030_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_4 :
    pcp030_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_5 :
    pcp030_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_6 :
    pcp030_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_7 :
    pcp030_odBoxOk 12
      ⟨59, 61, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_8 :
    pcp030_odBoxOk 12
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_9 :
    pcp030_odBoxOk 12
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_10 :
    pcp030_odBoxOk 12
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_11 :
    pcp030_odBoxOk 12
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_12 :
    pcp030_odBoxOk 12
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_13 :
    pcp030_odBoxOk 12
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_14 :
    pcp030_odBoxOk 12
      ⟨73, 75, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_15 :
    pcp030_odBoxOk 12
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_16 :
    pcp030_odBoxOk 12
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_17 :
    pcp030_odBoxOk 12
      ⟨79, 83, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_18 :
    pcp030_odBoxOk 12
      ⟨83, 87, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_19 :
    pcp030_odBoxOk 12
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_20 :
    pcp030_odBoxOk 12
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_21 :
    pcp030_odBoxOk 12
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_22 :
    pcp030_odBoxOk 12
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_23 :
    pcp030_odBoxOk 12
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_24 :
    pcp030_odBoxOk 12
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_25 :
    pcp030_odBoxOk 12
      ⟨111, 119, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_26 :
    pcp030_odBoxOk 12
      ⟨119, 127, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_27 :
    pcp030_odBoxOk 12
      ⟨127, 135, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_28 :
    pcp030_odBoxOk 12
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_29 :
    pcp030_odBoxOk 12
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_30 :
    pcp030_odBoxOk 12
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_31 :
    pcp030_odBoxOk 12
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_32 :
    pcp030_odBoxOk 12
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_33 :
    pcp030_odBoxOk 12
      ⟨175, 191, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od12_s0_34 :
    pcp030_odBoxOk 12
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp030_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 6, 1, true⟩, ⟨54, 55, 4, 35, 6, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩,
   ⟨58, 59, 4, 34, 6, 1, false⟩, ⟨59, 61, 4, 34, 9, 1, false⟩, ⟨61, 63, 4, 33, 7, 1, false⟩,
   ⟨63, 65, 4, 33, 7, 1, false⟩, ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 1, false⟩,
   ⟨69, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 5, 1, false⟩, ⟨73, 75, 4, 30, 5, 1, false⟩,
   ⟨75, 77, 4, 30, 7, 0, false⟩, ⟨77, 79, 4, 29, 6, 0, false⟩, ⟨79, 83, 4, 29, 7, 1, false⟩,
   ⟨83, 87, 4, 28, 6, 1, false⟩, ⟨87, 91, 4, 27, 6, 0, false⟩, ⟨91, 95, 4, 26, 6, 0, false⟩,
   ⟨95, 99, 4, 25, 5, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩,
   ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 119, 4, 21, 8, 0, false⟩, ⟨119, 127, 4, 19, 6, 0, false⟩,
   ⟨127, 135, 4, 17, 5, 0, false⟩, ⟨135, 143, 4, 15, 5, 0, false⟩, ⟨143, 151, 4, 13, 5, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 4, 0, false⟩, ⟨167, 175, 4, 7, 4, 0, false⟩,
   ⟨175, 191, 4, 5, 5, 0, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp030_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 12 48 1 192 4 52 4 pcp030_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od12_s0_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od12_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 12
        52 4 192 4) :=
  pcp030_oddSeg 12 52 4 (by decide) 192 4 (by decide)
    pcp030_od12_s0_boxes rfl pcp030_od12_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
