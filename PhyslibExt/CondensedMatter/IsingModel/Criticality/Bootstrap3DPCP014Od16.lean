/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 16 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od21_s0_0 :
    pcp014_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_1 :
    pcp014_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_2 :
    pcp014_odBoxOk 21
      ⟨91, 93, 4, 26, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_3 :
    pcp014_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_4 :
    pcp014_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_5 :
    pcp014_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_6 :
    pcp014_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_7 :
    pcp014_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_8 :
    pcp014_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_9 :
    pcp014_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_10 :
    pcp014_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_11 :
    pcp014_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_12 :
    pcp014_odBoxOk 21
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_13 :
    pcp014_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_14 :
    pcp014_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_15 :
    pcp014_odBoxOk 21
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_16 :
    pcp014_odBoxOk 21
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_17 :
    pcp014_odBoxOk 21
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_18 :
    pcp014_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_19 :
    pcp014_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_20 :
    pcp014_odBoxOk 21
      ⟨143, 151, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_21 :
    pcp014_odBoxOk 21
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_22 :
    pcp014_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_23 :
    pcp014_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_24 :
    pcp014_odBoxOk 21
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od21_s0_25 :
    pcp014_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp014_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 10, 1, false⟩,
   ⟨93, 95, 4, 25, 7, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩, ⟨97, 99, 4, 24, 7, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩,
   ⟨111, 115, 4, 21, 8, 1, false⟩, ⟨115, 119, 4, 20, 6, 1, false⟩, ⟨119, 123, 4, 19, 6, 1, false⟩,
   ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 151, 4, 13, 7, 1, false⟩,
   ⟨151, 159, 4, 11, 6, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp014_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 21 48 1 192 4 44 2 pcp014_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od21_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od21_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 21
        44 2 192 4) :=
  pcp014_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp014_od21_s0_boxes rfl pcp014_od21_s0_ok

theorem pcp014_od22_s0_0 :
    pcp014_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_1 :
    pcp014_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_2 :
    pcp014_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_3 :
    pcp014_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_4 :
    pcp014_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_5 :
    pcp014_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_6 :
    pcp014_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_7 :
    pcp014_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_8 :
    pcp014_odBoxOk 22
      ⟨107, 109, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_9 :
    pcp014_odBoxOk 22
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_10 :
    pcp014_odBoxOk 22
      ⟨113, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_11 :
    pcp014_odBoxOk 22
      ⟨117, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_12 :
    pcp014_odBoxOk 22
      ⟨121, 125, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_13 :
    pcp014_odBoxOk 22
      ⟨125, 129, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_14 :
    pcp014_odBoxOk 22
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_15 :
    pcp014_odBoxOk 22
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_16 :
    pcp014_odBoxOk 22
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_17 :
    pcp014_odBoxOk 22
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_18 :
    pcp014_odBoxOk 22
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_19 :
    pcp014_odBoxOk 22
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_20 :
    pcp014_odBoxOk 22
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_21 :
    pcp014_odBoxOk 22
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_22 :
    pcp014_odBoxOk 22
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_23 :
    pcp014_odBoxOk 22
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_24 :
    pcp014_odBoxOk 22
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_25 :
    pcp014_odBoxOk 22
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_26 :
    pcp014_odBoxOk 22
      ⟨177, 181, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_27 :
    pcp014_odBoxOk 22
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od22_s0_28 :
    pcp014_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp014_od22_s0_boxes : List OddFastBox :=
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
theorem pcp014_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 22 48 1 192 4 92 4 pcp014_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od22_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od22_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 22
        92 4 192 4) :=
  pcp014_oddSeg 22 92 4 (by decide) 192 4 (by decide)
    pcp014_od22_s0_boxes rfl pcp014_od22_s0_ok

theorem pcp014_od23_s0_0 :
    pcp014_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_1 :
    pcp014_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_2 :
    pcp014_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_3 :
    pcp014_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_4 :
    pcp014_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_5 :
    pcp014_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_6 :
    pcp014_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_7 :
    pcp014_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_8 :
    pcp014_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_9 :
    pcp014_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_10 :
    pcp014_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_11 :
    pcp014_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_12 :
    pcp014_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_13 :
    pcp014_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_14 :
    pcp014_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_15 :
    pcp014_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_16 :
    pcp014_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_17 :
    pcp014_odBoxOk 23
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_18 :
    pcp014_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_19 :
    pcp014_odBoxOk 23
      ⟨149, 157, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_20 :
    pcp014_odBoxOk 23
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_21 :
    pcp014_odBoxOk 23
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_22 :
    pcp014_odBoxOk 23
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od23_s0_23 :
    pcp014_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp014_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 8, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 121, 4, 19, 8, 1, false⟩,
   ⟨121, 125, 4, 18, 6, 1, false⟩, ⟨125, 129, 4, 17, 6, 1, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 157, 4, 11, 7, 1, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩,
   ⟨165, 173, 4, 7, 6, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp014_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 23 48 1 192 4 48 2 pcp014_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od23_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od23_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 23
        48 2 192 4) :=
  pcp014_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp014_od23_s0_boxes rfl pcp014_od23_s0_ok

theorem pcp014_od24_s0_0 :
    pcp014_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_1 :
    pcp014_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_2 :
    pcp014_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_3 :
    pcp014_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_4 :
    pcp014_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_5 :
    pcp014_odBoxOk 24
      ⟨55, 56, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_6 :
    pcp014_odBoxOk 24
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_7 :
    pcp014_odBoxOk 24
      ⟨29, 30, 1, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_8 :
    pcp014_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_9 :
    pcp014_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_10 :
    pcp014_odBoxOk 24
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_11 :
    pcp014_odBoxOk 24
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_12 :
    pcp014_odBoxOk 24
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_13 :
    pcp014_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_14 :
    pcp014_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_15 :
    pcp014_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_16 :
    pcp014_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_17 :
    pcp014_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_18 :
    pcp014_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_19 :
    pcp014_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_20 :
    pcp014_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_21 :
    pcp014_odBoxOk 24
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_22 :
    pcp014_odBoxOk 24
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_23 :
    pcp014_odBoxOk 24
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_24 :
    pcp014_odBoxOk 24
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od24_s0_25 :
    pcp014_odBoxOk 24
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 4, true⟩, ⟨51, 52, 2, 23, 9, 1, false⟩, ⟨52, 53, 2, 22, 6, 1, false⟩,
   ⟨53, 54, 2, 22, 5, 1, false⟩, ⟨54, 55, 2, 21, 5, 1, false⟩, ⟨55, 56, 2, 21, 5, 1, false⟩,
   ⟨28, 29, 1, 20, 7, 1, false⟩, ⟨29, 30, 1, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 6, 1, false⟩,
   ⟨31, 32, 1, 17, 5, 1, false⟩, ⟨32, 33, 1, 16, 7, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 3, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp014_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 24 48 1 48 1 50 2 pcp014_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od24_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od24_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 24
        50 2 48 1) :=
  pcp014_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp014_od24_s0_boxes rfl pcp014_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
