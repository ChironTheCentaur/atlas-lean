/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 14 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od21_s0_0 :
    pcp047_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_1 :
    pcp047_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_2 :
    pcp047_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_3 :
    pcp047_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_4 :
    pcp047_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_5 :
    pcp047_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_6 :
    pcp047_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_7 :
    pcp047_odBoxOk 21
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_8 :
    pcp047_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_9 :
    pcp047_odBoxOk 21
      ⟨105, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_10 :
    pcp047_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_11 :
    pcp047_odBoxOk 21
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_12 :
    pcp047_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_13 :
    pcp047_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_14 :
    pcp047_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_15 :
    pcp047_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_16 :
    pcp047_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_17 :
    pcp047_odBoxOk 21
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_18 :
    pcp047_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_19 :
    pcp047_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_20 :
    pcp047_odBoxOk 21
      ⟨149, 157, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_21 :
    pcp047_odBoxOk 21
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_22 :
    pcp047_odBoxOk 21
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_23 :
    pcp047_odBoxOk 21
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od21_s0_24 :
    pcp047_odBoxOk 21
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp047_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩,
   ⟨105, 109, 4, 22, 8, 1, false⟩, ⟨109, 113, 4, 21, 7, 1, false⟩, ⟨113, 117, 4, 20, 8, 0, false⟩,
   ⟨117, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 157, 4, 11, 7, 1, false⟩,
   ⟨157, 165, 4, 9, 6, 0, false⟩, ⟨165, 173, 4, 7, 6, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp047_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 21 48 1 192 4 44 2 pcp047_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od21_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od21_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 21
        44 2 192 4) :=
  pcp047_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp047_od21_s0_boxes rfl pcp047_od21_s0_ok

theorem pcp047_od22_s0_0 :
    pcp047_odBoxOk 22
      ⟨92, 93, 4, 25, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_1 :
    pcp047_odBoxOk 22
      ⟨93, 95, 4, 25, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_2 :
    pcp047_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_3 :
    pcp047_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_4 :
    pcp047_odBoxOk 22
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_5 :
    pcp047_odBoxOk 22
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_6 :
    pcp047_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_7 :
    pcp047_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_8 :
    pcp047_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_9 :
    pcp047_odBoxOk 22
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_10 :
    pcp047_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_11 :
    pcp047_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_12 :
    pcp047_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_13 :
    pcp047_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_14 :
    pcp047_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_15 :
    pcp047_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_16 :
    pcp047_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_17 :
    pcp047_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_18 :
    pcp047_odBoxOk 22
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_19 :
    pcp047_odBoxOk 22
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_20 :
    pcp047_odBoxOk 22
      ⟨155, 163, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_21 :
    pcp047_odBoxOk 22
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_22 :
    pcp047_odBoxOk 22
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_23 :
    pcp047_odBoxOk 22
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od22_s0_24 :
    pcp047_odBoxOk 22
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 6, 1, true⟩, ⟨93, 95, 4, 25, 11, 4, true⟩, ⟨95, 97, 4, 25, 7, 1, false⟩,
   ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 8, 0, false⟩, ⟨101, 103, 4, 23, 6, 0, false⟩,
   ⟨103, 105, 4, 23, 5, 0, false⟩, ⟨105, 107, 4, 22, 5, 0, false⟩, ⟨107, 111, 4, 22, 7, 1, false⟩,
   ⟨111, 115, 4, 21, 7, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 4, 0, false⟩, ⟨151, 155, 4, 11, 4, 0, false⟩, ⟨155, 163, 4, 10, 7, 1, false⟩,
   ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp047_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 22 48 1 384 8 92 4 pcp047_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od22_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od22_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 22
        92 4 384 8) :=
  pcp047_oddSeg 22 92 4 (by decide) 384 8 (by decide)
    pcp047_od22_s0_boxes rfl pcp047_od22_s0_ok

theorem pcp047_od23_s0_0 :
    pcp047_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_1 :
    pcp047_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_2 :
    pcp047_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_3 :
    pcp047_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_4 :
    pcp047_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_5 :
    pcp047_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_6 :
    pcp047_odBoxOk 23
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_7 :
    pcp047_odBoxOk 23
      ⟨109, 113, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_8 :
    pcp047_odBoxOk 23
      ⟨113, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_9 :
    pcp047_odBoxOk 23
      ⟨117, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_10 :
    pcp047_odBoxOk 23
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_11 :
    pcp047_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_12 :
    pcp047_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_13 :
    pcp047_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_14 :
    pcp047_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_15 :
    pcp047_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_16 :
    pcp047_odBoxOk 23
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_17 :
    pcp047_odBoxOk 23
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_18 :
    pcp047_odBoxOk 23
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_19 :
    pcp047_odBoxOk 23
      ⟨157, 165, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_20 :
    pcp047_odBoxOk 23
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_21 :
    pcp047_odBoxOk 23
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od23_s0_22 :
    pcp047_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
def pcp047_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 113, 4, 21, 8, 1, false⟩, ⟨113, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 121, 4, 19, 6, 1, false⟩, ⟨121, 125, 4, 18, 7, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 165, 4, 9, 7, 0, false⟩, ⟨165, 173, 4, 7, 6, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 1, false⟩]
theorem pcp047_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 23 48 1 192 4 48 2 pcp047_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od23_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od23_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 23
        48 2 192 4) :=
  pcp047_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp047_od23_s0_boxes rfl pcp047_od23_s0_ok

theorem pcp047_od24_s0_0 :
    pcp047_odBoxOk 24
      ⟨50, 51, 2, 23, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_1 :
    pcp047_odBoxOk 24
      ⟨102, 103, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_2 :
    pcp047_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_3 :
    pcp047_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_4 :
    pcp047_odBoxOk 24
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_5 :
    pcp047_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_6 :
    pcp047_odBoxOk 24
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_7 :
    pcp047_odBoxOk 24
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_8 :
    pcp047_odBoxOk 24
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_9 :
    pcp047_odBoxOk 24
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_10 :
    pcp047_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_11 :
    pcp047_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_12 :
    pcp047_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_13 :
    pcp047_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_14 :
    pcp047_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_15 :
    pcp047_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_16 :
    pcp047_odBoxOk 24
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_17 :
    pcp047_odBoxOk 24
      ⟨155, 163, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_18 :
    pcp047_odBoxOk 24
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_19 :
    pcp047_odBoxOk 24
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_20 :
    pcp047_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od24_s0_21 :
    pcp047_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 9, 4, true⟩, ⟨102, 103, 4, 23, 5, 1, false⟩, ⟨103, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 6, 0, false⟩, ⟨109, 111, 4, 21, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 7, 1, false⟩, ⟨115, 119, 4, 20, 7, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 4, 0, false⟩, ⟨155, 163, 4, 10, 7, 1, false⟩,
   ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp047_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 24 48 1 384 8 50 2 pcp047_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od24_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od24_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 24
        50 2 384 8) :=
  pcp047_oddSeg 24 50 2 (by decide) 384 8 (by decide)
    pcp047_od24_s0_boxes rfl pcp047_od24_s0_ok

theorem pcp047_od25_s0_0 :
    pcp047_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_1 :
    pcp047_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_2 :
    pcp047_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_3 :
    pcp047_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_4 :
    pcp047_odBoxOk 25
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_5 :
    pcp047_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_6 :
    pcp047_odBoxOk 25
      ⟨115, 119, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_7 :
    pcp047_odBoxOk 25
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_8 :
    pcp047_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_9 :
    pcp047_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_10 :
    pcp047_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_11 :
    pcp047_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_12 :
    pcp047_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_13 :
    pcp047_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_14 :
    pcp047_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_15 :
    pcp047_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_16 :
    pcp047_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_17 :
    pcp047_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_18 :
    pcp047_odBoxOk 25
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_19 :
    pcp047_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_20 :
    pcp047_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od25_s0_21 :
    pcp047_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 8, 0, false⟩, ⟨113, 115, 4, 20, 7, 0, false⟩,
   ⟨115, 119, 4, 20, 8, 1, false⟩, ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 8, 0, false⟩,
   ⟨127, 131, 4, 17, 7, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 171, 4, 8, 7, 0, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp047_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 25 48 1 384 8 52 2 pcp047_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od25_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od25_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 25
        52 2 384 8) :=
  pcp047_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp047_od25_s0_boxes rfl pcp047_od25_s0_ok

theorem pcp047_od26_s0_0 :
    pcp047_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_1 :
    pcp047_odBoxOk 26
      ⟨55, 56, 2, 21, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_2 :
    pcp047_odBoxOk 26
      ⟨56, 57, 2, 20, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_3 :
    pcp047_odBoxOk 26
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_4 :
    pcp047_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_5 :
    pcp047_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_6 :
    pcp047_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_7 :
    pcp047_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_8 :
    pcp047_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_9 :
    pcp047_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_10 :
    pcp047_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_11 :
    pcp047_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_12 :
    pcp047_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_13 :
    pcp047_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_14 :
    pcp047_odBoxOk 26
      ⟨77, 81, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_15 :
    pcp047_odBoxOk 26
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_16 :
    pcp047_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_17 :
    pcp047_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od26_s0_18 :
    pcp047_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 10, 1, false⟩, ⟨56, 57, 2, 20, 9, 0, false⟩,
   ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨58, 59, 2, 19, 5, 0, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩,
   ⟨61, 63, 2, 18, 6, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 81, 2, 10, 7, 1, false⟩,
   ⟨81, 85, 2, 8, 6, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp047_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 26 48 1 192 4 54 2 pcp047_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od26_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od26_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 26
        54 2 192 4) :=
  pcp047_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp047_od26_s0_boxes rfl pcp047_od26_s0_ok

theorem pcp047_od27_s0_0 :
    pcp047_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_1 :
    pcp047_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_2 :
    pcp047_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_3 :
    pcp047_odBoxOk 27
      ⟨117, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_4 :
    pcp047_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_5 :
    pcp047_odBoxOk 27
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_6 :
    pcp047_odBoxOk 27
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_7 :
    pcp047_odBoxOk 27
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_8 :
    pcp047_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_9 :
    pcp047_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_10 :
    pcp047_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_11 :
    pcp047_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_12 :
    pcp047_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_13 :
    pcp047_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_14 :
    pcp047_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_15 :
    pcp047_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_16 :
    pcp047_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_17 :
    pcp047_odBoxOk 27
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_18 :
    pcp047_odBoxOk 27
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od27_s0_19 :
    pcp047_odBoxOk 27
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 8, 0, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 8, 0, false⟩, ⟨119, 121, 4, 19, 7, 0, false⟩, ⟨121, 125, 4, 18, 8, 1, false⟩,
   ⟨125, 129, 4, 17, 7, 1, false⟩, ⟨129, 133, 4, 16, 8, 0, false⟩, ⟨133, 137, 4, 15, 7, 0, false⟩,
   ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 177, 4, 6, 6, 0, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp047_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 27 48 1 384 8 56 2 pcp047_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od27_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od27_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 27
        56 2 384 8) :=
  pcp047_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp047_od27_s0_boxes rfl pcp047_od27_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
