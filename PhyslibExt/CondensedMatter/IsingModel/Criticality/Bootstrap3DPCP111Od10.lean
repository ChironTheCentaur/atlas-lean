/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP111Core

/-!
# Parent Odd Continuum Chunk 10 for `[517/1000,324/625]x[5277/4000,2113/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp111_od11_s0_0 :
    pcp111_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_1 :
    pcp111_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_2 :
    pcp111_odBoxOk 11
      ⟨50, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_3 :
    pcp111_odBoxOk 11
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_4 :
    pcp111_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_5 :
    pcp111_odBoxOk 11
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_6 :
    pcp111_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_7 :
    pcp111_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_8 :
    pcp111_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_9 :
    pcp111_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_10 :
    pcp111_odBoxOk 11
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_11 :
    pcp111_odBoxOk 11
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_12 :
    pcp111_odBoxOk 11
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_13 :
    pcp111_odBoxOk 11
      ⟨63, 65, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_14 :
    pcp111_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_15 :
    pcp111_odBoxOk 11
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_16 :
    pcp111_odBoxOk 11
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_17 :
    pcp111_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_18 :
    pcp111_odBoxOk 11
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_19 :
    pcp111_odBoxOk 11
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_20 :
    pcp111_odBoxOk 11
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_21 :
    pcp111_odBoxOk 11
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_22 :
    pcp111_odBoxOk 11
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_23 :
    pcp111_odBoxOk 11
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_24 :
    pcp111_odBoxOk 11
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_25 :
    pcp111_odBoxOk 11
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_26 :
    pcp111_odBoxOk 11
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_27 :
    pcp111_odBoxOk 11
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_28 :
    pcp111_odBoxOk 11
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_29 :
    pcp111_odBoxOk 11
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_30 :
    pcp111_odBoxOk 11
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_31 :
    pcp111_odBoxOk 11
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_32 :
    pcp111_odBoxOk 11
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_33 :
    pcp111_odBoxOk 11
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_34 :
    pcp111_odBoxOk 11
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_35 :
    pcp111_odBoxOk 11
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_36 :
    pcp111_odBoxOk 11
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od11_s0_37 :
    pcp111_odBoxOk 11
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp111_od11_s0_boxes : List OddFastBox :=
  [⟨48, 49, 4, 36, 8, 4, true⟩, ⟨49, 50, 4, 36, 8, 1, true⟩, ⟨50, 51, 4, 36, 8, 1, false⟩,
   ⟨51, 52, 4, 36, 7, 1, false⟩, ⟨52, 53, 4, 35, 7, 1, false⟩, ⟨53, 54, 4, 35, 6, 1, false⟩,
   ⟨54, 55, 4, 35, 6, 1, false⟩, ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩,
   ⟨57, 58, 4, 34, 6, 1, false⟩, ⟨58, 59, 4, 34, 5, 1, false⟩, ⟨59, 61, 4, 34, 8, 1, false⟩,
   ⟨61, 63, 4, 33, 7, 1, false⟩, ⟨63, 65, 4, 33, 6, 1, false⟩, ⟨65, 67, 4, 32, 6, 1, false⟩,
   ⟨67, 69, 4, 32, 6, 0, false⟩, ⟨69, 71, 4, 31, 6, 0, false⟩, ⟨71, 73, 4, 31, 5, 0, false⟩,
   ⟨73, 75, 4, 30, 5, 0, false⟩, ⟨75, 77, 4, 30, 5, 0, false⟩, ⟨77, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 85, 4, 28, 6, 0, false⟩, ⟨85, 89, 4, 27, 6, 0, false⟩, ⟨89, 93, 4, 26, 5, 0, false⟩,
   ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 4, 0, false⟩, ⟨109, 113, 4, 21, 4, 0, false⟩, ⟨113, 121, 4, 20, 7, 0, false⟩,
   ⟨121, 129, 4, 18, 6, 0, false⟩, ⟨129, 137, 4, 16, 5, 0, false⟩, ⟨137, 145, 4, 14, 5, 0, false⟩,
   ⟨145, 153, 4, 12, 5, 0, false⟩, ⟨153, 161, 4, 10, 4, 0, false⟩, ⟨161, 169, 4, 8, 4, 0, false⟩,
   ⟨169, 177, 4, 6, 4, 0, false⟩, ⟨177, 192, 4, 4, 4, 0, false⟩]
theorem pcp111_od11_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 11 48 1 192 4 48 4 pcp111_od11_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od11_s0_37 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od11_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 11
        48 4 192 4) :=
  pcp111_oddSeg 11 48 4 (by decide) 192 4 (by decide)
    pcp111_od11_s0_boxes rfl pcp111_od11_s0_ok

theorem pcp111_od12_s0_0 :
    pcp111_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_1 :
    pcp111_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_2 :
    pcp111_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_3 :
    pcp111_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_4 :
    pcp111_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_5 :
    pcp111_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_6 :
    pcp111_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_7 :
    pcp111_odBoxOk 12
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_8 :
    pcp111_odBoxOk 12
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_9 :
    pcp111_odBoxOk 12
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_10 :
    pcp111_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_11 :
    pcp111_odBoxOk 12
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_12 :
    pcp111_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_13 :
    pcp111_odBoxOk 12
      ⟨35, 36, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_14 :
    pcp111_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_15 :
    pcp111_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_16 :
    pcp111_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_17 :
    pcp111_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_18 :
    pcp111_odBoxOk 12
      ⟨20, 21, 1, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_19 :
    pcp111_odBoxOk 12
      ⟨21, 22, 1, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_20 :
    pcp111_odBoxOk 12
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_21 :
    pcp111_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_22 :
    pcp111_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_23 :
    pcp111_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_24 :
    pcp111_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_25 :
    pcp111_odBoxOk 12
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_26 :
    pcp111_odBoxOk 12
      ⟨28, 30, 1, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_27 :
    pcp111_odBoxOk 12
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_28 :
    pcp111_odBoxOk 12
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_29 :
    pcp111_odBoxOk 12
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_30 :
    pcp111_odBoxOk 12
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_31 :
    pcp111_odBoxOk 12
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_32 :
    pcp111_odBoxOk 12
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_33 :
    pcp111_odBoxOk 12
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od12_s0_34 :
    pcp111_odBoxOk 12
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp111_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 7, 1, true⟩, ⟨54, 55, 4, 35, 7, 1, false⟩,
   ⟨55, 56, 4, 35, 6, 1, false⟩, ⟨56, 57, 4, 34, 6, 1, false⟩, ⟨57, 58, 4, 34, 6, 1, false⟩,
   ⟨58, 59, 4, 34, 6, 1, false⟩, ⟨59, 60, 4, 34, 5, 1, false⟩, ⟨30, 31, 2, 33, 8, 1, false⟩,
   ⟨31, 32, 2, 33, 7, 1, false⟩, ⟨32, 33, 2, 32, 6, 1, false⟩, ⟨33, 34, 2, 32, 6, 1, false⟩,
   ⟨34, 35, 2, 31, 6, 1, false⟩, ⟨35, 36, 2, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 6, 0, false⟩,
   ⟨37, 38, 2, 30, 6, 0, false⟩, ⟨38, 39, 2, 29, 5, 0, false⟩, ⟨39, 40, 2, 29, 5, 0, false⟩,
   ⟨20, 21, 1, 28, 8, 1, false⟩, ⟨21, 22, 1, 27, 7, 0, false⟩, ⟨22, 23, 1, 26, 6, 0, false⟩,
   ⟨23, 24, 1, 25, 5, 0, false⟩, ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 4, 0, false⟩, ⟨28, 30, 1, 20, 8, 0, false⟩,
   ⟨30, 32, 1, 18, 6, 0, false⟩, ⟨32, 34, 1, 16, 5, 0, false⟩, ⟨34, 36, 1, 14, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 5, 0, false⟩, ⟨38, 40, 1, 10, 4, 0, false⟩, ⟨40, 42, 1, 8, 4, 0, false⟩,
   ⟨42, 44, 1, 6, 4, 0, false⟩, ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp111_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 12 48 1 48 1 52 4 pcp111_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od12_s0_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od12_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 12
        52 4 48 1) :=
  pcp111_oddSeg 12 52 4 (by decide) 48 1 (by decide)
    pcp111_od12_s0_boxes rfl pcp111_od12_s0_ok

theorem pcp111_od13_s0_0 :
    pcp111_odBoxOk 13
      ⟨56, 57, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_1 :
    pcp111_odBoxOk 13
      ⟨57, 59, 4, 34, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_2 :
    pcp111_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_3 :
    pcp111_odBoxOk 13
      ⟨30, 31, 2, 33, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_4 :
    pcp111_odBoxOk 13
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_5 :
    pcp111_odBoxOk 13
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_6 :
    pcp111_odBoxOk 13
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_7 :
    pcp111_odBoxOk 13
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_8 :
    pcp111_odBoxOk 13
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_9 :
    pcp111_odBoxOk 13
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_10 :
    pcp111_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_11 :
    pcp111_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_12 :
    pcp111_odBoxOk 13
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_13 :
    pcp111_odBoxOk 13
      ⟨20, 21, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_14 :
    pcp111_odBoxOk 13
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_15 :
    pcp111_odBoxOk 13
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_16 :
    pcp111_odBoxOk 13
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_17 :
    pcp111_odBoxOk 13
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_18 :
    pcp111_odBoxOk 13
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_19 :
    pcp111_odBoxOk 13
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_20 :
    pcp111_odBoxOk 13
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_21 :
    pcp111_odBoxOk 13
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_22 :
    pcp111_odBoxOk 13
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_23 :
    pcp111_odBoxOk 13
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_24 :
    pcp111_odBoxOk 13
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_25 :
    pcp111_odBoxOk 13
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_26 :
    pcp111_odBoxOk 13
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_27 :
    pcp111_odBoxOk 13
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_28 :
    pcp111_odBoxOk 13
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_29 :
    pcp111_odBoxOk 13
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od13_s0_30 :
    pcp111_odBoxOk 13
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp111_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 7, 1, true⟩, ⟨57, 59, 4, 34, 9, 4, true⟩, ⟨59, 60, 4, 34, 6, 1, false⟩,
   ⟨30, 31, 2, 33, 11, 1, false⟩, ⟨31, 32, 2, 33, 7, 1, false⟩, ⟨32, 33, 2, 32, 7, 1, false⟩,
   ⟨33, 34, 2, 32, 6, 1, false⟩, ⟨34, 35, 2, 31, 6, 1, false⟩, ⟨35, 36, 2, 31, 7, 0, false⟩,
   ⟨36, 37, 2, 30, 6, 0, false⟩, ⟨37, 38, 2, 30, 5, 0, false⟩, ⟨38, 39, 2, 29, 5, 0, false⟩,
   ⟨39, 40, 2, 29, 5, 0, false⟩, ⟨20, 21, 1, 28, 7, 1, false⟩, ⟨21, 22, 1, 27, 6, 0, false⟩,
   ⟨22, 23, 1, 26, 6, 0, false⟩, ⟨23, 24, 1, 25, 5, 0, false⟩, ⟨24, 25, 1, 24, 5, 0, false⟩,
   ⟨25, 26, 1, 23, 5, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 4, 0, false⟩,
   ⟨28, 29, 1, 20, 4, 0, false⟩, ⟨29, 31, 1, 19, 7, 0, false⟩, ⟨31, 33, 1, 17, 6, 0, false⟩,
   ⟨33, 35, 1, 15, 5, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩,
   ⟨39, 41, 1, 9, 4, 0, false⟩, ⟨41, 43, 1, 7, 4, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp111_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 13 48 1 48 1 56 4 pcp111_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od13_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od13_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 13
        56 4 48 1) :=
  pcp111_oddSeg 13 56 4 (by decide) 48 1 (by decide)
    pcp111_od13_s0_boxes rfl pcp111_od13_s0_ok

theorem pcp111_od14_s0_0 :
    pcp111_odBoxOk 14
      ⟨60, 61, 4, 33, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_1 :
    pcp111_odBoxOk 14
      ⟨61, 63, 4, 33, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_2 :
    pcp111_odBoxOk 14
      ⟨63, 65, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_3 :
    pcp111_odBoxOk 14
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_4 :
    pcp111_odBoxOk 14
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_5 :
    pcp111_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_6 :
    pcp111_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_7 :
    pcp111_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_8 :
    pcp111_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_9 :
    pcp111_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_10 :
    pcp111_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_11 :
    pcp111_odBoxOk 14
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_12 :
    pcp111_odBoxOk 14
      ⟨85, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_13 :
    pcp111_odBoxOk 14
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_14 :
    pcp111_odBoxOk 14
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_15 :
    pcp111_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_16 :
    pcp111_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_17 :
    pcp111_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_18 :
    pcp111_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_19 :
    pcp111_odBoxOk 14
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_20 :
    pcp111_odBoxOk 14
      ⟨117, 125, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_21 :
    pcp111_odBoxOk 14
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_22 :
    pcp111_odBoxOk 14
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_23 :
    pcp111_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_24 :
    pcp111_odBoxOk 14
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_25 :
    pcp111_odBoxOk 14
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_26 :
    pcp111_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_27 :
    pcp111_odBoxOk 14
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od14_s0_28 :
    pcp111_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp111_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 6, 1, true⟩, ⟨61, 63, 4, 33, 10, 4, true⟩, ⟨63, 65, 4, 33, 10, 1, false⟩,
   ⟨65, 67, 4, 32, 6, 1, false⟩, ⟨67, 69, 4, 32, 6, 1, false⟩, ⟨69, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 73, 4, 31, 7, 0, false⟩, ⟨73, 75, 4, 30, 6, 0, false⟩, ⟨75, 77, 4, 30, 6, 0, false⟩,
   ⟨77, 79, 4, 29, 5, 0, false⟩, ⟨79, 81, 4, 29, 5, 0, false⟩, ⟨81, 85, 4, 28, 7, 1, false⟩,
   ⟨85, 89, 4, 27, 7, 0, false⟩, ⟨89, 93, 4, 26, 6, 0, false⟩, ⟨93, 97, 4, 25, 5, 0, false⟩,
   ⟨97, 101, 4, 24, 5, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 4, 0, false⟩, ⟨117, 125, 4, 19, 7, 0, false⟩,
   ⟨125, 133, 4, 17, 6, 0, false⟩, ⟨133, 141, 4, 15, 5, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩,
   ⟨149, 157, 4, 11, 5, 0, false⟩, ⟨157, 165, 4, 9, 4, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩,
   ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp111_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 14 48 1 192 4 60 4 pcp111_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od14_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od14_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 14
        60 4 192 4) :=
  pcp111_oddSeg 14 60 4 (by decide) 192 4 (by decide)
    pcp111_od14_s0_boxes rfl pcp111_od14_s0_ok

theorem pcp111_od15_s0_0 :
    pcp111_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_1 :
    pcp111_odBoxOk 15
      ⟨66, 67, 4, 32, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_2 :
    pcp111_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_3 :
    pcp111_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_4 :
    pcp111_odBoxOk 15
      ⟨71, 73, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_5 :
    pcp111_odBoxOk 15
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_6 :
    pcp111_odBoxOk 15
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_7 :
    pcp111_odBoxOk 15
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_8 :
    pcp111_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_9 :
    pcp111_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_10 :
    pcp111_odBoxOk 15
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_11 :
    pcp111_odBoxOk 15
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_12 :
    pcp111_odBoxOk 15
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_13 :
    pcp111_odBoxOk 15
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_14 :
    pcp111_odBoxOk 15
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_15 :
    pcp111_odBoxOk 15
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_16 :
    pcp111_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_17 :
    pcp111_odBoxOk 15
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_18 :
    pcp111_odBoxOk 15
      ⟨115, 123, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_19 :
    pcp111_odBoxOk 15
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_20 :
    pcp111_odBoxOk 15
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_21 :
    pcp111_odBoxOk 15
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_22 :
    pcp111_odBoxOk 15
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_23 :
    pcp111_odBoxOk 15
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_24 :
    pcp111_odBoxOk 15
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_25 :
    pcp111_odBoxOk 15
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp111_od15_s0_26 :
    pcp111_odBoxOk 15
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp111_od15_s0_boxes : List OddFastBox :=
  [⟨32, 33, 2, 32, 7, 4, true⟩, ⟨66, 67, 4, 32, 10, 0, false⟩, ⟨67, 69, 4, 32, 7, 1, false⟩,
   ⟨69, 71, 4, 31, 6, 1, false⟩, ⟨71, 73, 4, 31, 8, 0, false⟩, ⟨73, 75, 4, 30, 7, 0, false⟩,
   ⟨75, 77, 4, 30, 6, 0, false⟩, ⟨77, 79, 4, 29, 6, 0, false⟩, ⟨79, 81, 4, 29, 5, 0, false⟩,
   ⟨81, 83, 4, 28, 5, 0, false⟩, ⟨83, 87, 4, 28, 7, 1, false⟩, ⟨87, 91, 4, 27, 6, 0, false⟩,
   ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 5, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩,
   ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 4, 0, false⟩,
   ⟨115, 123, 4, 20, 7, 1, false⟩, ⟨123, 131, 4, 18, 6, 0, false⟩, ⟨131, 139, 4, 16, 5, 0, false⟩,
   ⟨139, 147, 4, 14, 5, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩, ⟨155, 163, 4, 10, 5, 0, false⟩,
   ⟨163, 171, 4, 8, 4, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩, ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp111_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp111_pPos pcp111_pNeg pcp111_pPosCol pcp111_pNegCol
      20680 20736 52770 52825 40000 15 48 1 192 4 32 2 pcp111_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp111_od15_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp111_od15_s0 :
    OnRect 20680 20736 52770 52825 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp111_alpha 48 1 15
        32 2 192 4) :=
  pcp111_oddSeg 15 32 2 (by decide) 192 4 (by decide)
    pcp111_od15_s0_boxes rfl pcp111_od15_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
