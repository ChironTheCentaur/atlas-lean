/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP127Core

/-!
# Parent Odd Continuum Chunk 14 for `[517/1000,10347/20000]x[2199/1600,11/8]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp127_od21_s0_0 :
    pcp127_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_1 :
    pcp127_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_2 :
    pcp127_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_3 :
    pcp127_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_4 :
    pcp127_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_5 :
    pcp127_odBoxOk 21
      ⟨97, 99, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_6 :
    pcp127_odBoxOk 21
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_7 :
    pcp127_odBoxOk 21
      ⟨101, 103, 4, 23, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_8 :
    pcp127_odBoxOk 21
      ⟨103, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_9 :
    pcp127_odBoxOk 21
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_10 :
    pcp127_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_11 :
    pcp127_odBoxOk 21
      ⟨109, 113, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_12 :
    pcp127_odBoxOk 21
      ⟨113, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_13 :
    pcp127_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_14 :
    pcp127_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_15 :
    pcp127_odBoxOk 21
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_16 :
    pcp127_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_17 :
    pcp127_odBoxOk 21
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_18 :
    pcp127_odBoxOk 21
      ⟨137, 145, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_19 :
    pcp127_odBoxOk 21
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_20 :
    pcp127_odBoxOk 21
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_21 :
    pcp127_odBoxOk 21
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_22 :
    pcp127_odBoxOk 21
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_23 :
    pcp127_odBoxOk 21
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od21_s0_24 :
    pcp127_odBoxOk 21
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 0, true⟩, ⟨90, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 7, 1, false⟩, ⟨95, 97, 4, 25, 7, 1, false⟩, ⟨97, 99, 4, 24, 7, 1, false⟩,
   ⟨99, 101, 4, 24, 7, 1, false⟩, ⟨101, 103, 4, 23, 9, 0, false⟩, ⟨103, 105, 4, 23, 7, 0, false⟩,
   ⟨105, 107, 4, 22, 6, 0, false⟩, ⟨107, 109, 4, 22, 6, 0, false⟩, ⟨109, 113, 4, 21, 8, 1, false⟩,
   ⟨113, 117, 4, 20, 7, 0, false⟩, ⟨117, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩,
   ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩,
   ⟨137, 145, 4, 14, 7, 0, false⟩, ⟨145, 153, 4, 12, 6, 0, false⟩, ⟨153, 161, 4, 10, 6, 0, false⟩,
   ⟨161, 169, 4, 8, 6, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp127_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 21 48 1 384 8 44 2 pcp127_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od21_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od21_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 21
        44 2 384 8) :=
  pcp127_oddSeg 21 44 2 (by decide) 384 8 (by decide)
    pcp127_od21_s0_boxes rfl pcp127_od21_s0_ok

theorem pcp127_od22_s0_0 :
    pcp127_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_1 :
    pcp127_odBoxOk 22
      ⟨93, 95, 4, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_2 :
    pcp127_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_3 :
    pcp127_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_4 :
    pcp127_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_5 :
    pcp127_odBoxOk 22
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_6 :
    pcp127_odBoxOk 22
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_7 :
    pcp127_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_8 :
    pcp127_odBoxOk 22
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_9 :
    pcp127_odBoxOk 22
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_10 :
    pcp127_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_11 :
    pcp127_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_12 :
    pcp127_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_13 :
    pcp127_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_14 :
    pcp127_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_15 :
    pcp127_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_16 :
    pcp127_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_17 :
    pcp127_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_18 :
    pcp127_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_19 :
    pcp127_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_20 :
    pcp127_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_21 :
    pcp127_odBoxOk 22
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_22 :
    pcp127_odBoxOk 22
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_23 :
    pcp127_odBoxOk 22
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_24 :
    pcp127_odBoxOk 22
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_25 :
    pcp127_odBoxOk 22
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_26 :
    pcp127_odBoxOk 22
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_27 :
    pcp127_odBoxOk 22
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od22_s0_28 :
    pcp127_odBoxOk 22
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 7, 3, true⟩, ⟨93, 95, 4, 25, 8, 4, true⟩, ⟨95, 97, 4, 25, 7, 0, false⟩,
   ⟨97, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 5, 0, false⟩, ⟨101, 103, 4, 23, 5, 0, false⟩,
   ⟨103, 105, 4, 23, 5, 0, false⟩, ⟨105, 107, 4, 22, 5, 0, false⟩, ⟨107, 111, 4, 22, 8, 0, false⟩,
   ⟨111, 115, 4, 21, 7, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩,
   ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp127_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 22 48 1 192 4 92 4 pcp127_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od22_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od22_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 22
        92 4 192 4) :=
  pcp127_oddSeg 22 92 4 (by decide) 192 4 (by decide)
    pcp127_od22_s0_boxes rfl pcp127_od22_s0_ok

theorem pcp127_od23_s0_0 :
    pcp127_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_1 :
    pcp127_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_2 :
    pcp127_odBoxOk 23
      ⟨99, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_3 :
    pcp127_odBoxOk 23
      ⟨101, 103, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_4 :
    pcp127_odBoxOk 23
      ⟨103, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_5 :
    pcp127_odBoxOk 23
      ⟨105, 107, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_6 :
    pcp127_odBoxOk 23
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_7 :
    pcp127_odBoxOk 23
      ⟨109, 111, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_8 :
    pcp127_odBoxOk 23
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_9 :
    pcp127_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_10 :
    pcp127_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_11 :
    pcp127_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_12 :
    pcp127_odBoxOk 23
      ⟨121, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_13 :
    pcp127_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_14 :
    pcp127_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_15 :
    pcp127_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_16 :
    pcp127_odBoxOk 23
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_17 :
    pcp127_odBoxOk 23
      ⟨141, 149, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_18 :
    pcp127_odBoxOk 23
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_19 :
    pcp127_odBoxOk 23
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_20 :
    pcp127_odBoxOk 23
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_21 :
    pcp127_odBoxOk 23
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od23_s0_22 :
    pcp127_odBoxOk 23
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp127_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨98, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 8, 1, false⟩,
   ⟨101, 103, 4, 23, 8, 0, false⟩, ⟨103, 105, 4, 23, 8, 0, false⟩, ⟨105, 107, 4, 22, 8, 0, false⟩,
   ⟨107, 109, 4, 22, 8, 0, false⟩, ⟨109, 111, 4, 21, 8, 0, false⟩, ⟨111, 113, 4, 21, 7, 0, false⟩,
   ⟨113, 115, 4, 20, 6, 0, false⟩, ⟨115, 117, 4, 20, 6, 0, false⟩, ⟨117, 121, 4, 19, 8, 0, false⟩,
   ⟨121, 125, 4, 18, 7, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 149, 4, 13, 7, 0, false⟩,
   ⟨149, 157, 4, 11, 6, 0, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp127_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 23 48 1 192 4 48 2 pcp127_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od23_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od23_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 23
        48 2 192 4) :=
  pcp127_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp127_od23_s0_boxes rfl pcp127_od23_s0_ok

theorem pcp127_od24_s0_0 :
    pcp127_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_1 :
    pcp127_odBoxOk 24
      ⟨51, 52, 2, 23, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_2 :
    pcp127_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_3 :
    pcp127_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_4 :
    pcp127_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_5 :
    pcp127_odBoxOk 24
      ⟨55, 57, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_6 :
    pcp127_odBoxOk 24
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_7 :
    pcp127_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_8 :
    pcp127_odBoxOk 24
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_9 :
    pcp127_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_10 :
    pcp127_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_11 :
    pcp127_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_12 :
    pcp127_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_13 :
    pcp127_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_14 :
    pcp127_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_15 :
    pcp127_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_16 :
    pcp127_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_17 :
    pcp127_odBoxOk 24
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_18 :
    pcp127_odBoxOk 24
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_19 :
    pcp127_odBoxOk 24
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_20 :
    pcp127_odBoxOk 24
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_21 :
    pcp127_odBoxOk 24
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_22 :
    pcp127_odBoxOk 24
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_23 :
    pcp127_odBoxOk 24
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od24_s0_24 :
    pcp127_odBoxOk 24
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 4, true⟩, ⟨51, 52, 2, 23, 11, 0, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 54, 2, 22, 5, 0, false⟩, ⟨54, 55, 2, 21, 5, 0, false⟩, ⟨55, 57, 2, 21, 8, 1, false⟩,
   ⟨57, 59, 2, 20, 7, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp127_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 24 48 1 96 2 50 2 pcp127_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od24_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od24_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 24
        50 2 96 2) :=
  pcp127_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp127_od24_s0_boxes rfl pcp127_od24_s0_ok

theorem pcp127_od25_s0_0 :
    pcp127_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_1 :
    pcp127_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_2 :
    pcp127_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_3 :
    pcp127_odBoxOk 25
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_4 :
    pcp127_odBoxOk 25
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_5 :
    pcp127_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_6 :
    pcp127_odBoxOk 25
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_7 :
    pcp127_odBoxOk 25
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_8 :
    pcp127_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_9 :
    pcp127_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_10 :
    pcp127_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_11 :
    pcp127_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_12 :
    pcp127_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_13 :
    pcp127_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_14 :
    pcp127_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_15 :
    pcp127_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_16 :
    pcp127_odBoxOk 25
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_17 :
    pcp127_odBoxOk 25
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_18 :
    pcp127_odBoxOk 25
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_19 :
    pcp127_odBoxOk 25
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_20 :
    pcp127_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od25_s0_21 :
    pcp127_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨106, 107, 4, 22, 6, 0, false⟩, ⟨107, 109, 4, 22, 8, 0, false⟩,
   ⟨109, 111, 4, 21, 7, 0, false⟩, ⟨111, 113, 4, 21, 7, 0, false⟩, ⟨113, 115, 4, 20, 7, 0, false⟩,
   ⟨115, 117, 4, 20, 7, 0, false⟩, ⟨117, 119, 4, 19, 7, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩,
   ⟨121, 123, 4, 18, 6, 0, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩, ⟨127, 131, 4, 17, 7, 0, false⟩,
   ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 155, 4, 12, 7, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩,
   ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp127_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 25 48 1 384 8 52 2 pcp127_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od25_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od25_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 25
        52 2 384 8) :=
  pcp127_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp127_od25_s0_boxes rfl pcp127_od25_s0_ok

theorem pcp127_od26_s0_0 :
    pcp127_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_1 :
    pcp127_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_2 :
    pcp127_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_3 :
    pcp127_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_4 :
    pcp127_odBoxOk 26
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_5 :
    pcp127_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_6 :
    pcp127_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_7 :
    pcp127_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_8 :
    pcp127_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_9 :
    pcp127_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_10 :
    pcp127_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_11 :
    pcp127_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_12 :
    pcp127_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_13 :
    pcp127_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_14 :
    pcp127_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_15 :
    pcp127_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_16 :
    pcp127_odBoxOk 26
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_17 :
    pcp127_odBoxOk 26
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_18 :
    pcp127_odBoxOk 26
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_19 :
    pcp127_odBoxOk 26
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_20 :
    pcp127_odBoxOk 26
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_21 :
    pcp127_odBoxOk 26
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od26_s0_22 :
    pcp127_odBoxOk 26
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp127_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 8, 3, true⟩, ⟨55, 56, 2, 21, 8, 0, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 58, 2, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 7, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp127_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 26 48 1 48 1 54 2 pcp127_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od26_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od26_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 26
        54 2 48 1) :=
  pcp127_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp127_od26_s0_boxes rfl pcp127_od26_s0_ok

theorem pcp127_od27_s0_0 :
    pcp127_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_1 :
    pcp127_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_2 :
    pcp127_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_3 :
    pcp127_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_4 :
    pcp127_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_5 :
    pcp127_odBoxOk 27
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_6 :
    pcp127_odBoxOk 27
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_7 :
    pcp127_odBoxOk 27
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_8 :
    pcp127_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_9 :
    pcp127_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_10 :
    pcp127_odBoxOk 27
      ⟨131, 135, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_11 :
    pcp127_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_12 :
    pcp127_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_13 :
    pcp127_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_14 :
    pcp127_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_15 :
    pcp127_odBoxOk 27
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_16 :
    pcp127_odBoxOk 27
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_17 :
    pcp127_odBoxOk 27
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_18 :
    pcp127_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od27_s0_19 :
    pcp127_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp127_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 6, 0, true⟩, ⟨114, 115, 4, 20, 6, 0, false⟩, ⟨115, 117, 4, 20, 7, 0, false⟩,
   ⟨117, 119, 4, 19, 6, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 123, 4, 18, 7, 0, false⟩,
   ⟨123, 125, 4, 18, 7, 0, false⟩, ⟨125, 127, 4, 17, 7, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 135, 4, 16, 8, 1, false⟩, ⟨135, 139, 4, 15, 7, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 159, 4, 11, 8, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp127_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 27 48 1 192 4 56 2 pcp127_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od27_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od27_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 27
        56 2 192 4) :=
  pcp127_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp127_od27_s0_boxes rfl pcp127_od27_s0_ok

theorem pcp127_od28_s0_0 :
    pcp127_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_1 :
    pcp127_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_2 :
    pcp127_odBoxOk 28
      ⟨60, 61, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_3 :
    pcp127_odBoxOk 28
      ⟨61, 63, 2, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_4 :
    pcp127_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_5 :
    pcp127_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_6 :
    pcp127_odBoxOk 28
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_7 :
    pcp127_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_8 :
    pcp127_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_9 :
    pcp127_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_10 :
    pcp127_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_11 :
    pcp127_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_12 :
    pcp127_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_13 :
    pcp127_odBoxOk 28
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_14 :
    pcp127_odBoxOk 28
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_15 :
    pcp127_odBoxOk 28
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_16 :
    pcp127_odBoxOk 28
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_17 :
    pcp127_odBoxOk 28
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_18 :
    pcp127_odBoxOk 28
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od28_s0_19 :
    pcp127_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 3, true⟩, ⟨59, 60, 2, 19, 7, 0, false⟩, ⟨60, 61, 2, 18, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 8, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 4, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp127_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 28 48 1 96 2 58 2 pcp127_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od28_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od28_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 28
        58 2 96 2) :=
  pcp127_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp127_od28_s0_boxes rfl pcp127_od28_s0_ok

theorem pcp127_od29_s0_0 :
    pcp127_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_1 :
    pcp127_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_2 :
    pcp127_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_3 :
    pcp127_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_4 :
    pcp127_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_5 :
    pcp127_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_6 :
    pcp127_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_7 :
    pcp127_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_8 :
    pcp127_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_9 :
    pcp127_odBoxOk 29
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_10 :
    pcp127_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_11 :
    pcp127_odBoxOk 29
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_12 :
    pcp127_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_13 :
    pcp127_odBoxOk 29
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_14 :
    pcp127_odBoxOk 29
      ⟨157, 165, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_15 :
    pcp127_odBoxOk 29
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_16 :
    pcp127_odBoxOk 29
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od29_s0_17 :
    pcp127_odBoxOk 29
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp127_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨122, 123, 4, 18, 5, 0, false⟩, ⟨123, 125, 4, 18, 7, 0, false⟩,
   ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩, ⟨129, 131, 4, 16, 6, 0, false⟩,
   ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 141, 4, 14, 8, 1, false⟩, ⟨141, 145, 4, 13, 7, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 165, 4, 9, 8, 0, false⟩,
   ⟨165, 173, 4, 7, 6, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp127_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 29 48 1 192 4 60 2 pcp127_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od29_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od29_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 29
        60 2 192 4) :=
  pcp127_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp127_od29_s0_boxes rfl pcp127_od29_s0_ok

theorem pcp127_od30_s0_0 :
    pcp127_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_1 :
    pcp127_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_2 :
    pcp127_odBoxOk 30
      ⟨32, 33, 1, 16, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_3 :
    pcp127_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_4 :
    pcp127_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_5 :
    pcp127_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_6 :
    pcp127_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_7 :
    pcp127_odBoxOk 30
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_8 :
    pcp127_odBoxOk 30
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_9 :
    pcp127_odBoxOk 30
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_10 :
    pcp127_odBoxOk 30
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_11 :
    pcp127_odBoxOk 30
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_12 :
    pcp127_odBoxOk 30
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_13 :
    pcp127_odBoxOk 30
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_14 :
    pcp127_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od30_s0_15 :
    pcp127_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 3, true⟩, ⟨63, 64, 2, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 11, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 1, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp127_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 30 48 1 48 1 62 2 pcp127_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od30_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od30_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 30
        62 2 48 1) :=
  pcp127_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp127_od30_s0_boxes rfl pcp127_od30_s0_ok

theorem pcp127_od31_s0_0 :
    pcp127_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_1 :
    pcp127_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_2 :
    pcp127_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_3 :
    pcp127_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_4 :
    pcp127_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_5 :
    pcp127_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_6 :
    pcp127_odBoxOk 31
      ⟨139, 143, 4, 14, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_7 :
    pcp127_odBoxOk 31
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_8 :
    pcp127_odBoxOk 31
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_9 :
    pcp127_odBoxOk 31
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_10 :
    pcp127_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_11 :
    pcp127_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_12 :
    pcp127_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_13 :
    pcp127_odBoxOk 31
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_14 :
    pcp127_odBoxOk 31
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od31_s0_15 :
    pcp127_odBoxOk 31
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp127_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨130, 131, 4, 16, 5, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 9, 1, false⟩, ⟨143, 147, 4, 13, 8, 1, false⟩, ⟨147, 151, 4, 12, 8, 0, false⟩,
   ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp127_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 31 48 1 192 4 64 2 pcp127_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od31_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od31_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 31
        64 2 192 4) :=
  pcp127_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp127_od31_s0_boxes rfl pcp127_od31_s0_ok

theorem pcp127_od32_s0_0 :
    pcp127_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_1 :
    pcp127_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_2 :
    pcp127_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_3 :
    pcp127_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_4 :
    pcp127_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_5 :
    pcp127_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_6 :
    pcp127_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_7 :
    pcp127_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_8 :
    pcp127_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_9 :
    pcp127_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_10 :
    pcp127_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_11 :
    pcp127_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_12 :
    pcp127_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od32_s0_13 :
    pcp127_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 3, true⟩, ⟨67, 68, 2, 15, 7, 0, false⟩, ⟨34, 35, 1, 14, 9, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp127_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 32 48 1 96 2 66 2 pcp127_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od32_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 32
        66 2 96 2) :=
  pcp127_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp127_od32_s0_boxes rfl pcp127_od32_s0_ok

theorem pcp127_od33_s0_0 :
    pcp127_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_1 :
    pcp127_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_2 :
    pcp127_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_3 :
    pcp127_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_4 :
    pcp127_odBoxOk 33
      ⟨143, 147, 4, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_5 :
    pcp127_odBoxOk 33
      ⟨147, 151, 4, 12, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_6 :
    pcp127_odBoxOk 33
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_7 :
    pcp127_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_8 :
    pcp127_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_9 :
    pcp127_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_10 :
    pcp127_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_11 :
    pcp127_odBoxOk 33
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_12 :
    pcp127_odBoxOk 33
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp127_od33_s0_13 :
    pcp127_odBoxOk 33
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp127_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨138, 139, 4, 14, 5, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 147, 4, 13, 9, 1, false⟩,
   ⟨147, 151, 4, 12, 12, 0, false⟩, ⟨151, 155, 4, 11, 8, 0, false⟩,
   ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp127_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp127_pPos pcp127_pNeg pcp127_pPosCol pcp127_pNegCol
      20680 20694 54975 55000 40000 33 48 1 384 8 68 2 pcp127_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp127_od33_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp127_od33_s0 :
    OnRect 20680 20694 54975 55000 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp127_alpha 48 1 33
        68 2 384 8) :=
  pcp127_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp127_od33_s0_boxes rfl pcp127_od33_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
