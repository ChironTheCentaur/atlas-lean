/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 16 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od23_s0_0 :
    pcp018_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_1 :
    pcp018_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_2 :
    pcp018_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_3 :
    pcp018_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_4 :
    pcp018_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_5 :
    pcp018_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_6 :
    pcp018_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_7 :
    pcp018_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_8 :
    pcp018_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_9 :
    pcp018_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_10 :
    pcp018_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_11 :
    pcp018_odBoxOk 23
      ⟨117, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_12 :
    pcp018_odBoxOk 23
      ⟨121, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_13 :
    pcp018_odBoxOk 23
      ⟨125, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_14 :
    pcp018_odBoxOk 23
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_15 :
    pcp018_odBoxOk 23
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_16 :
    pcp018_odBoxOk 23
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_17 :
    pcp018_odBoxOk 23
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_18 :
    pcp018_odBoxOk 23
      ⟨145, 153, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_19 :
    pcp018_odBoxOk 23
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_20 :
    pcp018_odBoxOk 23
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_21 :
    pcp018_odBoxOk 23
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_22 :
    pcp018_odBoxOk 23
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od23_s0_23 :
    pcp018_odBoxOk 23
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 121, 4, 19, 8, 1, false⟩,
   ⟨121, 125, 4, 18, 6, 1, false⟩, ⟨125, 129, 4, 17, 6, 1, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 153, 4, 12, 7, 1, false⟩, ⟨153, 161, 4, 10, 6, 0, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩,
   ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp018_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 23 48 1 384 8 48 2 pcp018_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od23_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od23_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 23
        48 2 384 8) :=
  pcp018_oddSeg 23 48 2 (by decide) 384 8 (by decide)
    pcp018_od23_s0_boxes rfl pcp018_od23_s0_ok

theorem pcp018_od24_s0_0 :
    pcp018_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_1 :
    pcp018_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_2 :
    pcp018_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_3 :
    pcp018_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_4 :
    pcp018_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_5 :
    pcp018_odBoxOk 24
      ⟨55, 57, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_6 :
    pcp018_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_7 :
    pcp018_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_8 :
    pcp018_odBoxOk 24
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_9 :
    pcp018_odBoxOk 24
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_10 :
    pcp018_odBoxOk 24
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_11 :
    pcp018_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_12 :
    pcp018_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_13 :
    pcp018_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_14 :
    pcp018_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_15 :
    pcp018_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_16 :
    pcp018_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_17 :
    pcp018_odBoxOk 24
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_18 :
    pcp018_odBoxOk 24
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_19 :
    pcp018_odBoxOk 24
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_20 :
    pcp018_odBoxOk 24
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_21 :
    pcp018_odBoxOk 24
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_22 :
    pcp018_odBoxOk 24
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_23 :
    pcp018_odBoxOk 24
      ⟨91, 95, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od24_s0_24 :
    pcp018_odBoxOk 24
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp018_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 4, true⟩, ⟨51, 52, 2, 23, 8, 1, false⟩, ⟨52, 53, 2, 22, 6, 1, false⟩,
   ⟨53, 54, 2, 22, 5, 1, false⟩, ⟨54, 55, 2, 21, 5, 1, false⟩, ⟨55, 57, 2, 21, 8, 1, false⟩,
   ⟨57, 59, 2, 20, 6, 1, false⟩, ⟨59, 61, 2, 19, 6, 1, false⟩, ⟨61, 63, 2, 18, 7, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 3, 0, false⟩, ⟨91, 95, 2, 3, 3, 1, false⟩,
   ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp018_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 24 48 1 96 2 50 2 pcp018_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od24_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od24_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 24
        50 2 96 2) :=
  pcp018_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp018_od24_s0_boxes rfl pcp018_od24_s0_ok

theorem pcp018_od25_s0_0 :
    pcp018_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_1 :
    pcp018_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_2 :
    pcp018_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_3 :
    pcp018_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_4 :
    pcp018_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_5 :
    pcp018_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_6 :
    pcp018_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_7 :
    pcp018_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_8 :
    pcp018_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_9 :
    pcp018_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_10 :
    pcp018_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_11 :
    pcp018_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_12 :
    pcp018_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_13 :
    pcp018_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_14 :
    pcp018_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_15 :
    pcp018_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_16 :
    pcp018_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_17 :
    pcp018_odBoxOk 25
      ⟨151, 159, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_18 :
    pcp018_odBoxOk 25
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_19 :
    pcp018_odBoxOk 25
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_20 :
    pcp018_odBoxOk 25
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od25_s0_21 :
    pcp018_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp018_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 123, 4, 18, 6, 1, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩, ⟨127, 131, 4, 17, 7, 1, false⟩,
   ⟨131, 135, 4, 16, 6, 1, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 7, 1, false⟩,
   ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp018_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 25 48 1 192 4 52 2 pcp018_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od25_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od25_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 25
        52 2 192 4) :=
  pcp018_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp018_od25_s0_boxes rfl pcp018_od25_s0_ok

theorem pcp018_od26_s0_0 :
    pcp018_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_1 :
    pcp018_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_2 :
    pcp018_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_3 :
    pcp018_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_4 :
    pcp018_odBoxOk 26
      ⟨29, 30, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_5 :
    pcp018_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_6 :
    pcp018_odBoxOk 26
      ⟨31, 32, 1, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_7 :
    pcp018_odBoxOk 26
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_8 :
    pcp018_odBoxOk 26
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_9 :
    pcp018_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_10 :
    pcp018_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_11 :
    pcp018_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_12 :
    pcp018_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_13 :
    pcp018_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_14 :
    pcp018_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_15 :
    pcp018_odBoxOk 26
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_16 :
    pcp018_odBoxOk 26
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_17 :
    pcp018_odBoxOk 26
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_18 :
    pcp018_odBoxOk 26
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_19 :
    pcp018_odBoxOk 26
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_20 :
    pcp018_odBoxOk 26
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od26_s0_21 :
    pcp018_odBoxOk 26
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp018_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 5, 1, false⟩,
   ⟨57, 58, 2, 20, 5, 1, false⟩, ⟨29, 30, 1, 19, 7, 1, false⟩, ⟨30, 31, 1, 18, 6, 1, false⟩,
   ⟨31, 32, 1, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 3, 0, false⟩, ⟨45, 47, 1, 3, 3, 1, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp018_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 26 48 1 48 1 54 2 pcp018_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od26_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od26_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 26
        54 2 48 1) :=
  pcp018_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp018_od26_s0_boxes rfl pcp018_od26_s0_ok

theorem pcp018_od27_s0_0 :
    pcp018_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_1 :
    pcp018_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_2 :
    pcp018_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_3 :
    pcp018_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_4 :
    pcp018_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_5 :
    pcp018_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_6 :
    pcp018_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_7 :
    pcp018_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_8 :
    pcp018_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_9 :
    pcp018_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_10 :
    pcp018_odBoxOk 27
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_11 :
    pcp018_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_12 :
    pcp018_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_13 :
    pcp018_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_14 :
    pcp018_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_15 :
    pcp018_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_16 :
    pcp018_odBoxOk 27
      ⟨155, 163, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_17 :
    pcp018_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_18 :
    pcp018_odBoxOk 27
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_19 :
    pcp018_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od27_s0_20 :
    pcp018_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 6, 1, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩,
   ⟨129, 131, 4, 16, 6, 1, false⟩, ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 6, 1, false⟩,
   ⟨139, 143, 4, 14, 6, 1, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 163, 4, 10, 8, 1, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩,
   ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp018_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 27 48 1 384 8 56 2 pcp018_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od27_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od27_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 27
        56 2 384 8) :=
  pcp018_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp018_od27_s0_boxes rfl pcp018_od27_s0_ok

theorem pcp018_od28_s0_0 :
    pcp018_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_1 :
    pcp018_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_2 :
    pcp018_odBoxOk 28
      ⟨60, 61, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_3 :
    pcp018_odBoxOk 28
      ⟨61, 63, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_4 :
    pcp018_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_5 :
    pcp018_odBoxOk 28
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_6 :
    pcp018_odBoxOk 28
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_7 :
    pcp018_odBoxOk 28
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_8 :
    pcp018_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_9 :
    pcp018_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_10 :
    pcp018_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_11 :
    pcp018_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_12 :
    pcp018_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_13 :
    pcp018_odBoxOk 28
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_14 :
    pcp018_odBoxOk 28
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_15 :
    pcp018_odBoxOk 28
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_16 :
    pcp018_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_17 :
    pcp018_odBoxOk 28
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od28_s0_18 :
    pcp018_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 5, 1, false⟩,
   ⟨61, 63, 2, 18, 8, 1, false⟩, ⟨63, 65, 2, 17, 6, 1, false⟩, ⟨65, 67, 2, 16, 7, 0, false⟩,
   ⟨67, 69, 2, 15, 6, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 1, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp018_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 28 48 1 192 4 58 2 pcp018_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od28_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od28_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 28
        58 2 192 4) :=
  pcp018_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp018_od28_s0_boxes rfl pcp018_od28_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
