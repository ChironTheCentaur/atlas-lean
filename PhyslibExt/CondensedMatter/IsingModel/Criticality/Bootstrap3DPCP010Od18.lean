/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP010Core

/-!
# Parent Odd Continuum Chunk 18 for `[517/1000,5177/10000]x[5593/4000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp010_od24_s0_0 :
    pcp010_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_1 :
    pcp010_odBoxOk 24
      ⟨101, 102, 4, 23, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_2 :
    pcp010_odBoxOk 24
      ⟨102, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_3 :
    pcp010_odBoxOk 24
      ⟨103, 104, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_4 :
    pcp010_odBoxOk 24
      ⟨104, 105, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_5 :
    pcp010_odBoxOk 24
      ⟨105, 106, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_6 :
    pcp010_odBoxOk 24
      ⟨53, 54, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_7 :
    pcp010_odBoxOk 24
      ⟨54, 55, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_8 :
    pcp010_odBoxOk 24
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_9 :
    pcp010_odBoxOk 24
      ⟨56, 57, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_10 :
    pcp010_odBoxOk 24
      ⟨57, 58, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_11 :
    pcp010_odBoxOk 24
      ⟨58, 59, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_12 :
    pcp010_odBoxOk 24
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_13 :
    pcp010_odBoxOk 24
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_14 :
    pcp010_odBoxOk 24
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_15 :
    pcp010_odBoxOk 24
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_16 :
    pcp010_odBoxOk 24
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_17 :
    pcp010_odBoxOk 24
      ⟨64, 65, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_18 :
    pcp010_odBoxOk 24
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_19 :
    pcp010_odBoxOk 24
      ⟨33, 34, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_20 :
    pcp010_odBoxOk 24
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_21 :
    pcp010_odBoxOk 24
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_22 :
    pcp010_odBoxOk 24
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_23 :
    pcp010_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_24 :
    pcp010_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_25 :
    pcp010_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_26 :
    pcp010_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_27 :
    pcp010_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_28 :
    pcp010_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_29 :
    pcp010_odBoxOk 24
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_30 :
    pcp010_odBoxOk 24
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_31 :
    pcp010_odBoxOk 24
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od24_s0_32 :
    pcp010_odBoxOk 24
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od24_s0_boxes : List OddFastBox :=
  [⟨100, 101, 4, 23, 7, 1, true⟩, ⟨101, 102, 4, 23, 7, 1, true⟩, ⟨102, 103, 4, 23, 7, 1, false⟩,
   ⟨103, 104, 4, 23, 6, 1, false⟩, ⟨104, 105, 4, 22, 6, 1, false⟩, ⟨105, 106, 4, 22, 6, 1, false⟩,
   ⟨53, 54, 2, 22, 10, 1, false⟩, ⟨54, 55, 2, 21, 8, 1, false⟩, ⟨55, 56, 2, 21, 7, 1, false⟩,
   ⟨56, 57, 2, 20, 7, 1, false⟩, ⟨57, 58, 2, 20, 7, 1, false⟩, ⟨58, 59, 2, 19, 7, 0, false⟩,
   ⟨59, 60, 2, 19, 7, 0, false⟩, ⟨60, 61, 2, 18, 6, 0, false⟩, ⟨61, 62, 2, 18, 6, 0, false⟩,
   ⟨62, 63, 2, 17, 6, 0, false⟩, ⟨63, 64, 2, 17, 5, 0, false⟩, ⟨64, 65, 2, 16, 5, 0, false⟩,
   ⟨65, 66, 2, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 7, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 4, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp010_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 24 48 1 48 1 100 4 pcp010_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od24_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od24_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 24
        100 4 48 1) :=
  pcp010_oddSeg 24 100 4 (by decide) 48 1 (by decide)
    pcp010_od24_s0_boxes rfl pcp010_od24_s0_ok

theorem pcp010_od25_s0_0 :
    pcp010_odBoxOk 25
      ⟨104, 105, 4, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_1 :
    pcp010_odBoxOk 25
      ⟨105, 106, 4, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_2 :
    pcp010_odBoxOk 25
      ⟨106, 107, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_3 :
    pcp010_odBoxOk 25
      ⟨107, 108, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_4 :
    pcp010_odBoxOk 25
      ⟨108, 109, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_5 :
    pcp010_odBoxOk 25
      ⟨109, 111, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_6 :
    pcp010_odBoxOk 25
      ⟨111, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_7 :
    pcp010_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_8 :
    pcp010_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_9 :
    pcp010_odBoxOk 25
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_10 :
    pcp010_odBoxOk 25
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_11 :
    pcp010_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_12 :
    pcp010_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_13 :
    pcp010_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_14 :
    pcp010_odBoxOk 25
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_15 :
    pcp010_odBoxOk 25
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_16 :
    pcp010_odBoxOk 25
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_17 :
    pcp010_odBoxOk 25
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_18 :
    pcp010_odBoxOk 25
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_19 :
    pcp010_odBoxOk 25
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_20 :
    pcp010_odBoxOk 25
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_21 :
    pcp010_odBoxOk 25
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_22 :
    pcp010_odBoxOk 25
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_23 :
    pcp010_odBoxOk 25
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_24 :
    pcp010_odBoxOk 25
      ⟨147, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_25 :
    pcp010_odBoxOk 25
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_26 :
    pcp010_odBoxOk 25
      ⟨151, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_27 :
    pcp010_odBoxOk 25
      ⟨153, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_28 :
    pcp010_odBoxOk 25
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_29 :
    pcp010_odBoxOk 25
      ⟨157, 159, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_30 :
    pcp010_odBoxOk 25
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_31 :
    pcp010_odBoxOk 25
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_32 :
    pcp010_odBoxOk 25
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_33 :
    pcp010_odBoxOk 25
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_34 :
    pcp010_odBoxOk 25
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_35 :
    pcp010_odBoxOk 25
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_36 :
    pcp010_odBoxOk 25
      ⟨183, 187, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_37 :
    pcp010_odBoxOk 25
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od25_s0_38 :
    pcp010_odBoxOk 25
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od25_s0_boxes : List OddFastBox :=
  [⟨104, 105, 4, 22, 7, 1, true⟩, ⟨105, 106, 4, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 7, 1, false⟩,
   ⟨107, 108, 4, 22, 6, 1, false⟩, ⟨108, 109, 4, 21, 6, 1, false⟩, ⟨109, 111, 4, 21, 9, 1, false⟩,
   ⟨111, 113, 4, 21, 7, 1, false⟩, ⟨113, 115, 4, 20, 7, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 7, 0, false⟩, ⟨119, 121, 4, 19, 7, 0, false⟩, ⟨121, 123, 4, 18, 6, 0, false⟩,
   ⟨123, 125, 4, 18, 6, 0, false⟩, ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩,
   ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 5, 0, false⟩, ⟨139, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 143, 4, 13, 5, 0, false⟩, ⟨143, 145, 4, 13, 5, 0, false⟩, ⟨145, 147, 4, 12, 5, 0, false⟩,
   ⟨147, 149, 4, 12, 5, 0, false⟩, ⟨149, 151, 4, 11, 5, 0, false⟩, ⟨151, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 155, 4, 10, 5, 0, false⟩, ⟨155, 157, 4, 10, 5, 0, false⟩, ⟨157, 159, 4, 9, 5, 0, false⟩,
   ⟨159, 163, 4, 9, 8, 1, false⟩, ⟨163, 167, 4, 8, 8, 1, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩,
   ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩,
   ⟨183, 187, 4, 3, 3, 1, false⟩, ⟨374, 379, 8, 2, 2, 0, false⟩, ⟨379, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 25 48 1 384 8 104 4 pcp010_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od25_s0_38 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od25_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 25
        104 4 384 8) :=
  pcp010_oddSeg 25 104 4 (by decide) 384 8 (by decide)
    pcp010_od25_s0_boxes rfl pcp010_od25_s0_ok

theorem pcp010_od26_s0_0 :
    pcp010_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_1 :
    pcp010_odBoxOk 26
      ⟨109, 110, 4, 21, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_2 :
    pcp010_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_3 :
    pcp010_odBoxOk 26
      ⟨111, 112, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_4 :
    pcp010_odBoxOk 26
      ⟨56, 57, 2, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_5 :
    pcp010_odBoxOk 26
      ⟨57, 58, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_6 :
    pcp010_odBoxOk 26
      ⟨58, 59, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_7 :
    pcp010_odBoxOk 26
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_8 :
    pcp010_odBoxOk 26
      ⟨60, 61, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_9 :
    pcp010_odBoxOk 26
      ⟨61, 62, 2, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_10 :
    pcp010_odBoxOk 26
      ⟨62, 63, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_11 :
    pcp010_odBoxOk 26
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_12 :
    pcp010_odBoxOk 26
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_13 :
    pcp010_odBoxOk 26
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_14 :
    pcp010_odBoxOk 26
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_15 :
    pcp010_odBoxOk 26
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_16 :
    pcp010_odBoxOk 26
      ⟨34, 35, 1, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_17 :
    pcp010_odBoxOk 26
      ⟨35, 36, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_18 :
    pcp010_odBoxOk 26
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_19 :
    pcp010_odBoxOk 26
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_20 :
    pcp010_odBoxOk 26
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_21 :
    pcp010_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_22 :
    pcp010_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_23 :
    pcp010_odBoxOk 26
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_24 :
    pcp010_odBoxOk 26
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_25 :
    pcp010_odBoxOk 26
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_26 :
    pcp010_odBoxOk 26
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_27 :
    pcp010_odBoxOk 26
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od26_s0_28 :
    pcp010_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp010_od26_s0_boxes : List OddFastBox :=
  [⟨108, 109, 4, 21, 7, 1, true⟩, ⟨109, 110, 4, 21, 7, 1, true⟩, ⟨110, 111, 4, 21, 6, 1, false⟩,
   ⟨111, 112, 4, 21, 6, 1, false⟩, ⟨56, 57, 2, 20, 9, 1, false⟩, ⟨57, 58, 2, 20, 8, 1, false⟩,
   ⟨58, 59, 2, 19, 7, 1, false⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 7, 1, false⟩,
   ⟨61, 62, 2, 18, 8, 0, false⟩, ⟨62, 63, 2, 17, 7, 0, false⟩, ⟨63, 64, 2, 17, 6, 0, false⟩,
   ⟨64, 65, 2, 16, 6, 0, false⟩, ⟨65, 66, 2, 16, 6, 0, false⟩, ⟨66, 67, 2, 15, 6, 0, false⟩,
   ⟨67, 68, 2, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 8, 1, false⟩, ⟨35, 36, 1, 13, 7, 0, false⟩,
   ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 6, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp010_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 26 48 1 48 1 108 4 pcp010_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od26_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od26_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 26
        108 4 48 1) :=
  pcp010_oddSeg 26 108 4 (by decide) 48 1 (by decide)
    pcp010_od26_s0_boxes rfl pcp010_od26_s0_ok

theorem pcp010_od27_s0_0 :
    pcp010_odBoxOk 27
      ⟨112, 113, 4, 20, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_1 :
    pcp010_odBoxOk 27
      ⟨113, 114, 4, 20, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_2 :
    pcp010_odBoxOk 27
      ⟨114, 115, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_3 :
    pcp010_odBoxOk 27
      ⟨115, 116, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_4 :
    pcp010_odBoxOk 27
      ⟨58, 59, 2, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_5 :
    pcp010_odBoxOk 27
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_6 :
    pcp010_odBoxOk 27
      ⟨60, 61, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_7 :
    pcp010_odBoxOk 27
      ⟨61, 62, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_8 :
    pcp010_odBoxOk 27
      ⟨62, 63, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_9 :
    pcp010_odBoxOk 27
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_10 :
    pcp010_odBoxOk 27
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_11 :
    pcp010_odBoxOk 27
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_12 :
    pcp010_odBoxOk 27
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_13 :
    pcp010_odBoxOk 27
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_14 :
    pcp010_odBoxOk 27
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_15 :
    pcp010_odBoxOk 27
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_16 :
    pcp010_odBoxOk 27
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_17 :
    pcp010_odBoxOk 27
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_18 :
    pcp010_odBoxOk 27
      ⟨72, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_19 :
    pcp010_odBoxOk 27
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_20 :
    pcp010_odBoxOk 27
      ⟨37, 38, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_21 :
    pcp010_odBoxOk 27
      ⟨38, 39, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_22 :
    pcp010_odBoxOk 27
      ⟨39, 40, 1, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_23 :
    pcp010_odBoxOk 27
      ⟨40, 41, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_24 :
    pcp010_odBoxOk 27
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_25 :
    pcp010_odBoxOk 27
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_26 :
    pcp010_odBoxOk 27
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_27 :
    pcp010_odBoxOk 27
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_28 :
    pcp010_odBoxOk 27
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_29 :
    pcp010_odBoxOk 27
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od27_s0_30 :
    pcp010_odBoxOk 27
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp010_od27_s0_boxes : List OddFastBox :=
  [⟨112, 113, 4, 20, 7, 1, true⟩, ⟨113, 114, 4, 20, 7, 1, true⟩, ⟨114, 115, 4, 20, 7, 1, false⟩,
   ⟨115, 116, 4, 20, 6, 1, false⟩, ⟨58, 59, 2, 19, 9, 1, false⟩, ⟨59, 60, 2, 19, 7, 1, false⟩,
   ⟨60, 61, 2, 18, 7, 1, false⟩, ⟨61, 62, 2, 18, 6, 1, false⟩, ⟨62, 63, 2, 17, 7, 0, false⟩,
   ⟨63, 64, 2, 17, 7, 0, false⟩, ⟨64, 65, 2, 16, 6, 0, false⟩, ⟨65, 66, 2, 16, 6, 0, false⟩,
   ⟨66, 67, 2, 15, 6, 0, false⟩, ⟨67, 68, 2, 15, 6, 0, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩,
   ⟨69, 70, 2, 14, 6, 0, false⟩, ⟨70, 71, 2, 13, 6, 0, false⟩, ⟨71, 72, 2, 13, 5, 0, false⟩,
   ⟨72, 73, 2, 12, 5, 0, false⟩, ⟨73, 74, 2, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 8, 1, false⟩,
   ⟨38, 39, 1, 10, 7, 1, false⟩, ⟨39, 40, 1, 9, 7, 1, false⟩, ⟨40, 41, 1, 8, 7, 1, false⟩,
   ⟨41, 42, 1, 7, 7, 1, false⟩, ⟨42, 43, 1, 6, 6, 1, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩,
   ⟨44, 45, 1, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩,
   ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp010_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 27 48 1 48 1 112 4 pcp010_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od27_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od27_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 27
        112 4 48 1) :=
  pcp010_oddSeg 27 112 4 (by decide) 48 1 (by decide)
    pcp010_od27_s0_boxes rfl pcp010_od27_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
