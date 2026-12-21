/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 15 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od22_s0_0 :
    pcp017_odBoxOk 22
      ⟨92, 93, 4, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_1 :
    pcp017_odBoxOk 22
      ⟨93, 94, 4, 25, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_2 :
    pcp017_odBoxOk 22
      ⟨94, 95, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_3 :
    pcp017_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_4 :
    pcp017_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_5 :
    pcp017_odBoxOk 22
      ⟨99, 101, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_6 :
    pcp017_odBoxOk 22
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_7 :
    pcp017_odBoxOk 22
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_8 :
    pcp017_odBoxOk 22
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_9 :
    pcp017_odBoxOk 22
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_10 :
    pcp017_odBoxOk 22
      ⟨111, 115, 4, 21, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_11 :
    pcp017_odBoxOk 22
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_12 :
    pcp017_odBoxOk 22
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_13 :
    pcp017_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_14 :
    pcp017_odBoxOk 22
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_15 :
    pcp017_odBoxOk 22
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_16 :
    pcp017_odBoxOk 22
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_17 :
    pcp017_odBoxOk 22
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_18 :
    pcp017_odBoxOk 22
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_19 :
    pcp017_odBoxOk 22
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_20 :
    pcp017_odBoxOk 22
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_21 :
    pcp017_odBoxOk 22
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_22 :
    pcp017_odBoxOk 22
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_23 :
    pcp017_odBoxOk 22
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_24 :
    pcp017_odBoxOk 22
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_25 :
    pcp017_odBoxOk 22
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_26 :
    pcp017_odBoxOk 22
      ⟨175, 183, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_27 :
    pcp017_odBoxOk 22
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od22_s0_28 :
    pcp017_odBoxOk 22
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od22_s0_boxes : List OddFastBox :=
  [⟨92, 93, 4, 25, 7, 1, true⟩, ⟨93, 94, 4, 25, 6, 1, true⟩, ⟨94, 95, 4, 25, 5, 1, false⟩,
   ⟨95, 97, 4, 25, 7, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 5, 1, false⟩,
   ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩, ⟨105, 107, 4, 22, 5, 0, false⟩,
   ⟨107, 111, 4, 22, 7, 1, false⟩, ⟨111, 115, 4, 21, 9, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩,
   ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 4, 0, false⟩,
   ⟨167, 171, 4, 7, 4, 0, false⟩, ⟨171, 175, 4, 6, 4, 0, false⟩, ⟨175, 183, 4, 5, 5, 1, false⟩,
   ⟨366, 375, 8, 3, 3, 0, false⟩, ⟨375, 384, 8, 2, 2, 0, false⟩]
theorem pcp017_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 22 48 1 384 8 92 4 pcp017_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od22_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od22_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 22
        92 4 384 8) :=
  pcp017_oddSeg 22 92 4 (by decide) 384 8 (by decide)
    pcp017_od22_s0_boxes rfl pcp017_od22_s0_ok

theorem pcp017_od23_s0_0 :
    pcp017_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_1 :
    pcp017_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_2 :
    pcp017_odBoxOk 23
      ⟨99, 101, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_3 :
    pcp017_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_4 :
    pcp017_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_5 :
    pcp017_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_6 :
    pcp017_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_7 :
    pcp017_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_8 :
    pcp017_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_9 :
    pcp017_odBoxOk 23
      ⟨113, 115, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_10 :
    pcp017_odBoxOk 23
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_11 :
    pcp017_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_12 :
    pcp017_odBoxOk 23
      ⟨119, 123, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_13 :
    pcp017_odBoxOk 23
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_14 :
    pcp017_odBoxOk 23
      ⟨127, 131, 4, 17, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_15 :
    pcp017_odBoxOk 23
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_16 :
    pcp017_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_17 :
    pcp017_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_18 :
    pcp017_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_19 :
    pcp017_odBoxOk 23
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_20 :
    pcp017_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_21 :
    pcp017_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_22 :
    pcp017_odBoxOk 23
      ⟨159, 167, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_23 :
    pcp017_odBoxOk 23
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_24 :
    pcp017_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od23_s0_25 :
    pcp017_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp017_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 9, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 8, 0, false⟩, ⟨115, 117, 4, 20, 7, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩,
   ⟨119, 123, 4, 19, 8, 1, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 10, 0, false⟩, ⟨131, 135, 4, 16, 7, 0, false⟩,
   ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩,
   ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩,
   ⟨159, 167, 4, 9, 8, 1, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp017_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 23 48 1 192 4 48 2 pcp017_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od23_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od23_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 23
        48 2 192 4) :=
  pcp017_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp017_od23_s0_boxes rfl pcp017_od23_s0_ok

theorem pcp017_od24_s0_0 :
    pcp017_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_1 :
    pcp017_odBoxOk 24
      ⟨101, 103, 4, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_2 :
    pcp017_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_3 :
    pcp017_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_4 :
    pcp017_odBoxOk 24
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_5 :
    pcp017_odBoxOk 24
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_6 :
    pcp017_odBoxOk 24
      ⟨111, 115, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_7 :
    pcp017_odBoxOk 24
      ⟨115, 119, 4, 20, 13, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_8 :
    pcp017_odBoxOk 24
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_9 :
    pcp017_odBoxOk 24
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_10 :
    pcp017_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_11 :
    pcp017_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_12 :
    pcp017_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_13 :
    pcp017_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_14 :
    pcp017_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_15 :
    pcp017_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_16 :
    pcp017_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_17 :
    pcp017_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_18 :
    pcp017_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_19 :
    pcp017_odBoxOk 24
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_20 :
    pcp017_odBoxOk 24
      ⟨167, 171, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_21 :
    pcp017_odBoxOk 24
      ⟨171, 179, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_22 :
    pcp017_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od24_s0_23 :
    pcp017_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od24_s0_boxes : List OddFastBox :=
  [⟨100, 101, 4, 23, 7, 1, true⟩, ⟨101, 103, 4, 23, 7, 4, true⟩, ⟨103, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 111, 4, 21, 6, 0, false⟩,
   ⟨111, 115, 4, 21, 7, 1, false⟩, ⟨115, 119, 4, 20, 13, 0, false⟩,
   ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 4, 0, false⟩,
   ⟨167, 171, 4, 7, 4, 0, false⟩, ⟨171, 179, 4, 6, 6, 1, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp017_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 24 48 1 384 8 100 4 pcp017_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od24_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od24_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 24
        100 4 384 8) :=
  pcp017_oddSeg 24 100 4 (by decide) 384 8 (by decide)
    pcp017_od24_s0_boxes rfl pcp017_od24_s0_ok

theorem pcp017_od25_s0_0 :
    pcp017_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_1 :
    pcp017_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_2 :
    pcp017_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_3 :
    pcp017_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_4 :
    pcp017_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_5 :
    pcp017_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_6 :
    pcp017_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_7 :
    pcp017_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_8 :
    pcp017_odBoxOk 25
      ⟨119, 121, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_9 :
    pcp017_odBoxOk 25
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_10 :
    pcp017_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_11 :
    pcp017_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_12 :
    pcp017_odBoxOk 25
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_13 :
    pcp017_odBoxOk 25
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_14 :
    pcp017_odBoxOk 25
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_15 :
    pcp017_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_16 :
    pcp017_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_17 :
    pcp017_odBoxOk 25
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_18 :
    pcp017_odBoxOk 25
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_19 :
    pcp017_odBoxOk 25
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_20 :
    pcp017_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_21 :
    pcp017_odBoxOk 25
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_22 :
    pcp017_odBoxOk 25
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od25_s0_23 :
    pcp017_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp017_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 8, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 8, 0, false⟩,
   ⟨121, 123, 4, 18, 7, 0, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩, ⟨127, 131, 4, 17, 7, 1, false⟩,
   ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 8, 0, false⟩, ⟨139, 143, 4, 14, 7, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 175, 4, 7, 7, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp017_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 25 48 1 192 4 52 2 pcp017_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od25_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od25_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 25
        52 2 192 4) :=
  pcp017_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp017_od25_s0_boxes rfl pcp017_od25_s0_ok

theorem pcp017_od26_s0_0 :
    pcp017_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_1 :
    pcp017_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_2 :
    pcp017_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_3 :
    pcp017_odBoxOk 26
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_4 :
    pcp017_odBoxOk 26
      ⟨29, 30, 1, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_5 :
    pcp017_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_6 :
    pcp017_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_7 :
    pcp017_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_8 :
    pcp017_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_9 :
    pcp017_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_10 :
    pcp017_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_11 :
    pcp017_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_12 :
    pcp017_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_13 :
    pcp017_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_14 :
    pcp017_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_15 :
    pcp017_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_16 :
    pcp017_odBoxOk 26
      ⟨41, 43, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_17 :
    pcp017_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_18 :
    pcp017_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od26_s0_19 :
    pcp017_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 9, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 58, 2, 20, 7, 0, false⟩, ⟨29, 30, 1, 19, 9, 1, false⟩, ⟨30, 31, 1, 18, 6, 1, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 1, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp017_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 26 48 1 96 2 54 2 pcp017_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od26_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od26_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 26
        54 2 96 2) :=
  pcp017_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp017_od26_s0_boxes rfl pcp017_od26_s0_ok

theorem pcp017_od27_s0_0 :
    pcp017_odBoxOk 27
      ⟨56, 57, 2, 20, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_1 :
    pcp017_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_2 :
    pcp017_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_3 :
    pcp017_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_4 :
    pcp017_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_5 :
    pcp017_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_6 :
    pcp017_odBoxOk 27
      ⟨123, 125, 4, 18, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_7 :
    pcp017_odBoxOk 27
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_8 :
    pcp017_odBoxOk 27
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_9 :
    pcp017_odBoxOk 27
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_10 :
    pcp017_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_11 :
    pcp017_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_12 :
    pcp017_odBoxOk 27
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_13 :
    pcp017_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_14 :
    pcp017_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_15 :
    pcp017_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_16 :
    pcp017_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_17 :
    pcp017_odBoxOk 27
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_18 :
    pcp017_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_19 :
    pcp017_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_20 :
    pcp017_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od27_s0_21 :
    pcp017_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp017_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 9, 0, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 9, 0, false⟩, ⟨125, 127, 4, 17, 7, 0, false⟩, ⟨127, 131, 4, 17, 8, 1, false⟩,
   ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩, ⟨139, 143, 4, 14, 6, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp017_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 27 48 1 192 4 56 2 pcp017_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od27_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od27_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 27
        56 2 192 4) :=
  pcp017_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp017_od27_s0_boxes rfl pcp017_od27_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
