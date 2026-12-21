/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 14 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od25_s0_0 :
    pcp051_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_1 :
    pcp051_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_2 :
    pcp051_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_3 :
    pcp051_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_4 :
    pcp051_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_5 :
    pcp051_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_6 :
    pcp051_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_7 :
    pcp051_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_8 :
    pcp051_odBoxOk 25
      ⟨119, 121, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_9 :
    pcp051_odBoxOk 25
      ⟨121, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_10 :
    pcp051_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_11 :
    pcp051_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_12 :
    pcp051_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_13 :
    pcp051_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_14 :
    pcp051_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_15 :
    pcp051_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_16 :
    pcp051_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_17 :
    pcp051_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_18 :
    pcp051_odBoxOk 25
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_19 :
    pcp051_odBoxOk 25
      ⟨159, 167, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_20 :
    pcp051_odBoxOk 25
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_21 :
    pcp051_odBoxOk 25
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od25_s0_22 :
    pcp051_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 5, 1, false⟩,
   ⟨121, 123, 4, 18, 5, 1, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩, ⟨127, 131, 4, 17, 7, 1, false⟩,
   ⟨131, 135, 4, 16, 6, 1, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 167, 4, 9, 8, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp051_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 25 48 1 192 4 52 2 pcp051_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od25_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od25_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 25
        52 2 192 4) :=
  pcp051_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp051_od25_s0_boxes rfl pcp051_od25_s0_ok

theorem pcp051_od26_s0_0 :
    pcp051_odBoxOk 26
      ⟨54, 55, 2, 21, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_1 :
    pcp051_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_2 :
    pcp051_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_3 :
    pcp051_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_4 :
    pcp051_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_5 :
    pcp051_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_6 :
    pcp051_odBoxOk 26
      ⟨63, 67, 2, 17, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_7 :
    pcp051_odBoxOk 26
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_8 :
    pcp051_odBoxOk 26
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_9 :
    pcp051_odBoxOk 26
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_10 :
    pcp051_odBoxOk 26
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_11 :
    pcp051_odBoxOk 26
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_12 :
    pcp051_odBoxOk 26
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od26_s0_13 :
    pcp051_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 12, 1, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 59, 2, 20, 7, 1, false⟩, ⟨59, 61, 2, 19, 7, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 67, 2, 17, 9, 1, false⟩, ⟨67, 71, 2, 15, 7, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp051_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 26 48 1 96 2 54 2 pcp051_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od26_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od26_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 26
        54 2 96 2) :=
  pcp051_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp051_od26_s0_boxes rfl pcp051_od26_s0_ok

theorem pcp051_od27_s0_0 :
    pcp051_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_1 :
    pcp051_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_2 :
    pcp051_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_3 :
    pcp051_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_4 :
    pcp051_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_5 :
    pcp051_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_6 :
    pcp051_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_7 :
    pcp051_odBoxOk 27
      ⟨125, 127, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_8 :
    pcp051_odBoxOk 27
      ⟨127, 129, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_9 :
    pcp051_odBoxOk 27
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_10 :
    pcp051_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_11 :
    pcp051_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_12 :
    pcp051_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_13 :
    pcp051_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_14 :
    pcp051_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_15 :
    pcp051_odBoxOk 27
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_16 :
    pcp051_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_17 :
    pcp051_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_18 :
    pcp051_odBoxOk 27
      ⟨165, 173, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_19 :
    pcp051_odBoxOk 27
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_20 :
    pcp051_odBoxOk 27
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od27_s0_21 :
    pcp051_odBoxOk 27
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp051_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 1, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 5, 1, false⟩, ⟨127, 129, 4, 17, 5, 1, false⟩,
   ⟨129, 133, 4, 16, 8, 1, false⟩, ⟨133, 137, 4, 15, 7, 1, false⟩, ⟨137, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 145, 4, 13, 7, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 173, 4, 7, 7, 1, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩,
   ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp051_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 27 48 1 384 8 56 2 pcp051_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od27_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od27_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 27
        56 2 384 8) :=
  pcp051_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp051_od27_s0_boxes rfl pcp051_od27_s0_ok

theorem pcp051_od28_s0_0 :
    pcp051_odBoxOk 28
      ⟨58, 59, 2, 19, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_1 :
    pcp051_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_2 :
    pcp051_odBoxOk 28
      ⟨30, 31, 1, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_3 :
    pcp051_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_4 :
    pcp051_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_5 :
    pcp051_odBoxOk 28
      ⟨33, 35, 1, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_6 :
    pcp051_odBoxOk 28
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_7 :
    pcp051_odBoxOk 28
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_8 :
    pcp051_odBoxOk 28
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_9 :
    pcp051_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_10 :
    pcp051_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od28_s0_11 :
    pcp051_odBoxOk 28
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 9, 1, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨30, 31, 1, 18, 9, 1, false⟩,
   ⟨31, 32, 1, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 35, 1, 15, 8, 1, false⟩,
   ⟨35, 37, 1, 13, 7, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp051_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 28 48 1 48 1 58 2 pcp051_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od28_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od28_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 28
        58 2 48 1) :=
  pcp051_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp051_od28_s0_boxes rfl pcp051_od28_s0_ok

theorem pcp051_od29_s0_0 :
    pcp051_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_1 :
    pcp051_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_2 :
    pcp051_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_3 :
    pcp051_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_4 :
    pcp051_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_5 :
    pcp051_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_6 :
    pcp051_odBoxOk 29
      ⟨131, 135, 4, 16, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_7 :
    pcp051_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_8 :
    pcp051_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_9 :
    pcp051_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_10 :
    pcp051_odBoxOk 29
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_11 :
    pcp051_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_12 :
    pcp051_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_13 :
    pcp051_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_14 :
    pcp051_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_15 :
    pcp051_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_16 :
    pcp051_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_17 :
    pcp051_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od29_s0_18 :
    pcp051_odBoxOk 29
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 135, 4, 16, 9, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩,
   ⟨143, 147, 4, 13, 6, 1, false⟩, ⟨147, 151, 4, 12, 8, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp051_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 29 48 1 192 4 60 2 pcp051_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od29_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od29_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 29
        60 2 192 4) :=
  pcp051_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp051_od29_s0_boxes rfl pcp051_od29_s0_ok

theorem pcp051_od30_s0_0 :
    pcp051_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_1 :
    pcp051_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_2 :
    pcp051_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_3 :
    pcp051_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_4 :
    pcp051_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_5 :
    pcp051_odBoxOk 30
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_6 :
    pcp051_odBoxOk 30
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_7 :
    pcp051_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_8 :
    pcp051_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_9 :
    pcp051_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od30_s0_10 :
    pcp051_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 1, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 8, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 37, 1, 13, 8, 0, false⟩,
   ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp051_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 30 48 1 48 1 62 2 pcp051_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od30_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od30_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 30
        62 2 48 1) :=
  pcp051_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp051_od30_s0_boxes rfl pcp051_od30_s0_ok

theorem pcp051_od31_s0_0 :
    pcp051_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_1 :
    pcp051_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_2 :
    pcp051_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_3 :
    pcp051_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_4 :
    pcp051_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_5 :
    pcp051_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_6 :
    pcp051_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_7 :
    pcp051_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_8 :
    pcp051_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_9 :
    pcp051_odBoxOk 31
      ⟨155, 159, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_10 :
    pcp051_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_11 :
    pcp051_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_12 :
    pcp051_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_13 :
    pcp051_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_14 :
    pcp051_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_15 :
    pcp051_odBoxOk 31
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od31_s0_16 :
    pcp051_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp051_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩, ⟨151, 155, 4, 11, 6, 1, false⟩,
   ⟨155, 159, 4, 10, 8, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 187, 4, 4, 4, 1, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp051_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 31 48 1 192 4 64 2 pcp051_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od31_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od31_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 31
        64 2 192 4) :=
  pcp051_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp051_od31_s0_boxes rfl pcp051_od31_s0_ok

theorem pcp051_od32_s0_0 :
    pcp051_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_1 :
    pcp051_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_2 :
    pcp051_odBoxOk 32
      ⟨34, 35, 1, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_3 :
    pcp051_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_4 :
    pcp051_odBoxOk 32
      ⟨36, 38, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_5 :
    pcp051_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_6 :
    pcp051_odBoxOk 32
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_7 :
    pcp051_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_8 :
    pcp051_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od32_s0_9 :
    pcp051_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp051_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 1, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 8, 1, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 38, 1, 12, 9, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp051_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 32 48 1 48 1 66 2 pcp051_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od32_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od32_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 32
        66 2 48 1) :=
  pcp051_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp051_od32_s0_boxes rfl pcp051_od32_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
