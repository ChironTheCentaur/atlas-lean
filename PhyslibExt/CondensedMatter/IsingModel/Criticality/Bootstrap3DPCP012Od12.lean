/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP012Core

/-!
# Parent Odd Continuum Chunk 12 for `[5177/10000,324/625]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp012_od16_s0_0 :
    pcp012_odBoxOk 16
      ⟨68, 69, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_1 :
    pcp012_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_2 :
    pcp012_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_3 :
    pcp012_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_4 :
    pcp012_odBoxOk 16
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_5 :
    pcp012_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_6 :
    pcp012_odBoxOk 16
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_7 :
    pcp012_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_8 :
    pcp012_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_9 :
    pcp012_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_10 :
    pcp012_odBoxOk 16
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_11 :
    pcp012_odBoxOk 16
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_12 :
    pcp012_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_13 :
    pcp012_odBoxOk 16
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_14 :
    pcp012_odBoxOk 16
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_15 :
    pcp012_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_16 :
    pcp012_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_17 :
    pcp012_odBoxOk 16
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_18 :
    pcp012_odBoxOk 16
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_19 :
    pcp012_odBoxOk 16
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_20 :
    pcp012_odBoxOk 16
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_21 :
    pcp012_odBoxOk 16
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_22 :
    pcp012_odBoxOk 16
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_23 :
    pcp012_odBoxOk 16
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_24 :
    pcp012_odBoxOk 16
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_25 :
    pcp012_odBoxOk 16
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od16_s0_26 :
    pcp012_odBoxOk 16
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp012_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 6, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 8, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 7, 0, false⟩, ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨40, 41, 2, 28, 6, 0, false⟩,
   ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨21, 22, 1, 27, 7, 1, false⟩, ⟨22, 23, 1, 26, 6, 0, false⟩,
   ⟨23, 24, 1, 25, 6, 0, false⟩, ⟨24, 25, 1, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 5, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 4, 0, false⟩,
   ⟨29, 31, 1, 19, 7, 0, false⟩, ⟨31, 33, 1, 17, 6, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩,
   ⟨35, 37, 1, 13, 5, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 4, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp012_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 16 48 1 48 1 68 4 pcp012_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od16_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od16_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 16
        68 4 48 1) :=
  pcp012_oddSeg 16 68 4 (by decide) 48 1 (by decide)
    pcp012_od16_s0_boxes rfl pcp012_od16_s0_ok

theorem pcp012_od17_s0_0 :
    pcp012_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_1 :
    pcp012_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_2 :
    pcp012_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_3 :
    pcp012_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_4 :
    pcp012_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_5 :
    pcp012_odBoxOk 17
      ⟨77, 79, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_6 :
    pcp012_odBoxOk 17
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_7 :
    pcp012_odBoxOk 17
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_8 :
    pcp012_odBoxOk 17
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_9 :
    pcp012_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_10 :
    pcp012_odBoxOk 17
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_11 :
    pcp012_odBoxOk 17
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_12 :
    pcp012_odBoxOk 17
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_13 :
    pcp012_odBoxOk 17
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_14 :
    pcp012_odBoxOk 17
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_15 :
    pcp012_odBoxOk 17
      ⟨97, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_16 :
    pcp012_odBoxOk 17
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_17 :
    pcp012_odBoxOk 17
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_18 :
    pcp012_odBoxOk 17
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_19 :
    pcp012_odBoxOk 17
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_20 :
    pcp012_odBoxOk 17
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_21 :
    pcp012_odBoxOk 17
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_22 :
    pcp012_odBoxOk 17
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_23 :
    pcp012_odBoxOk 17
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_24 :
    pcp012_odBoxOk 17
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_25 :
    pcp012_odBoxOk 17
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_26 :
    pcp012_odBoxOk 17
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_27 :
    pcp012_odBoxOk 17
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_28 :
    pcp012_odBoxOk 17
      ⟨149, 157, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_29 :
    pcp012_odBoxOk 17
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_30 :
    pcp012_odBoxOk 17
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_31 :
    pcp012_odBoxOk 17
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od17_s0_32 :
    pcp012_odBoxOk 17
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp012_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 79, 4, 29, 8, 1, false⟩,
   ⟨79, 81, 4, 29, 7, 1, false⟩, ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩,
   ⟨85, 87, 4, 27, 6, 0, false⟩, ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩,
   ⟨91, 93, 4, 26, 5, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 97, 4, 25, 5, 0, false⟩,
   ⟨97, 101, 4, 24, 7, 1, false⟩, ⟨101, 105, 4, 23, 7, 0, false⟩, ⟨105, 109, 4, 22, 6, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 4, 0, false⟩, ⟨141, 145, 4, 13, 4, 0, false⟩,
   ⟨145, 149, 4, 12, 4, 0, false⟩, ⟨149, 157, 4, 11, 7, 0, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩,
   ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp012_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 17 48 1 192 4 72 4 pcp012_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od17_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od17_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 17
        72 4 192 4) :=
  pcp012_oddSeg 17 72 4 (by decide) 192 4 (by decide)
    pcp012_od17_s0_boxes rfl pcp012_od17_s0_ok

theorem pcp012_od18_s0_0 :
    pcp012_odBoxOk 18
      ⟨76, 77, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_1 :
    pcp012_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_2 :
    pcp012_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_3 :
    pcp012_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_4 :
    pcp012_odBoxOk 18
      ⟨81, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_5 :
    pcp012_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_6 :
    pcp012_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_7 :
    pcp012_odBoxOk 18
      ⟨87, 91, 4, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_8 :
    pcp012_odBoxOk 18
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_9 :
    pcp012_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_10 :
    pcp012_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_11 :
    pcp012_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_12 :
    pcp012_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_13 :
    pcp012_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_14 :
    pcp012_odBoxOk 18
      ⟨115, 123, 4, 20, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_15 :
    pcp012_odBoxOk 18
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_16 :
    pcp012_odBoxOk 18
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_17 :
    pcp012_odBoxOk 18
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_18 :
    pcp012_odBoxOk 18
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_19 :
    pcp012_odBoxOk 18
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_20 :
    pcp012_odBoxOk 18
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_21 :
    pcp012_odBoxOk 18
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od18_s0_22 :
    pcp012_odBoxOk 18
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp012_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 6, 1, true⟩, ⟨77, 78, 4, 29, 6, 1, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 81, 4, 29, 8, 1, false⟩, ⟨81, 83, 4, 28, 8, 0, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩,
   ⟨85, 87, 4, 27, 6, 0, false⟩, ⟨87, 91, 4, 27, 9, 1, false⟩, ⟨91, 95, 4, 26, 6, 0, false⟩,
   ⟨95, 99, 4, 25, 6, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩,
   ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 123, 4, 20, 10, 0, false⟩, ⟨123, 131, 4, 18, 6, 0, false⟩,
   ⟨131, 139, 4, 16, 6, 0, false⟩, ⟨139, 147, 4, 14, 5, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩,
   ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩,
   ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp012_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 18 48 1 192 4 76 4 pcp012_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od18_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od18_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 18
        76 4 192 4) :=
  pcp012_oddSeg 18 76 4 (by decide) 192 4 (by decide)
    pcp012_od18_s0_boxes rfl pcp012_od18_s0_ok

theorem pcp012_od19_s0_0 :
    pcp012_odBoxOk 19
      ⟨80, 81, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_1 :
    pcp012_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_2 :
    pcp012_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_3 :
    pcp012_odBoxOk 19
      ⟨83, 84, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_4 :
    pcp012_odBoxOk 19
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_5 :
    pcp012_odBoxOk 19
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_6 :
    pcp012_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_7 :
    pcp012_odBoxOk 19
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_8 :
    pcp012_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_9 :
    pcp012_odBoxOk 19
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_10 :
    pcp012_odBoxOk 19
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_11 :
    pcp012_odBoxOk 19
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_12 :
    pcp012_odBoxOk 19
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_13 :
    pcp012_odBoxOk 19
      ⟨51, 53, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_14 :
    pcp012_odBoxOk 19
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_15 :
    pcp012_odBoxOk 19
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_16 :
    pcp012_odBoxOk 19
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_17 :
    pcp012_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_18 :
    pcp012_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_19 :
    pcp012_odBoxOk 19
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_20 :
    pcp012_odBoxOk 19
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_21 :
    pcp012_odBoxOk 19
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_22 :
    pcp012_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_23 :
    pcp012_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_24 :
    pcp012_odBoxOk 19
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_25 :
    pcp012_odBoxOk 19
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_26 :
    pcp012_odBoxOk 19
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_27 :
    pcp012_odBoxOk 19
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_28 :
    pcp012_odBoxOk 19
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_29 :
    pcp012_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od19_s0_30 :
    pcp012_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp012_od19_s0_boxes : List OddFastBox :=
  [⟨80, 81, 4, 28, 7, 0, true⟩, ⟨81, 82, 4, 28, 6, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩,
   ⟨83, 84, 4, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 7, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩,
   ⟨44, 45, 2, 26, 7, 0, false⟩, ⟨45, 46, 2, 26, 6, 0, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 48, 2, 25, 5, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩, ⟨49, 50, 2, 24, 5, 0, false⟩,
   ⟨50, 51, 2, 23, 5, 0, false⟩, ⟨51, 53, 2, 23, 7, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 4, 0, false⟩, ⟨75, 77, 2, 11, 4, 0, false⟩, ⟨77, 81, 2, 10, 7, 0, false⟩,
   ⟨81, 85, 2, 8, 6, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp012_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 19 48 1 192 4 80 4 pcp012_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od19_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od19_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 19
        80 4 192 4) :=
  pcp012_oddSeg 19 80 4 (by decide) 192 4 (by decide)
    pcp012_od19_s0_boxes rfl pcp012_od19_s0_ok

theorem pcp012_od20_s0_0 :
    pcp012_odBoxOk 20
      ⟨42, 43, 2, 27, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_1 :
    pcp012_odBoxOk 20
      ⟨86, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_2 :
    pcp012_odBoxOk 20
      ⟨87, 89, 4, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_3 :
    pcp012_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_4 :
    pcp012_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_5 :
    pcp012_odBoxOk 20
      ⟨93, 97, 4, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_6 :
    pcp012_odBoxOk 20
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_7 :
    pcp012_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_8 :
    pcp012_odBoxOk 20
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_9 :
    pcp012_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_10 :
    pcp012_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_11 :
    pcp012_odBoxOk 20
      ⟨117, 125, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_12 :
    pcp012_odBoxOk 20
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_13 :
    pcp012_odBoxOk 20
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_14 :
    pcp012_odBoxOk 20
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_15 :
    pcp012_odBoxOk 20
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_16 :
    pcp012_odBoxOk 20
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_17 :
    pcp012_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_18 :
    pcp012_odBoxOk 20
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od20_s0_19 :
    pcp012_odBoxOk 20
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp012_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 12, 4, true⟩, ⟨86, 87, 4, 27, 7, 0, false⟩, ⟨87, 89, 4, 27, 7, 1, false⟩,
   ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 6, 0, false⟩, ⟨93, 97, 4, 25, 8, 1, false⟩,
   ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 125, 4, 19, 8, 0, false⟩,
   ⟨125, 133, 4, 17, 6, 0, false⟩, ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩,
   ⟨149, 157, 4, 11, 5, 0, false⟩, ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp012_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 20 48 1 192 4 42 2 pcp012_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od20_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od20_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 20
        42 2 192 4) :=
  pcp012_oddSeg 20 42 2 (by decide) 192 4 (by decide)
    pcp012_od20_s0_boxes rfl pcp012_od20_s0_ok

theorem pcp012_od21_s0_0 :
    pcp012_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_1 :
    pcp012_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_2 :
    pcp012_odBoxOk 21
      ⟨91, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_3 :
    pcp012_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_4 :
    pcp012_odBoxOk 21
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_5 :
    pcp012_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_6 :
    pcp012_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_7 :
    pcp012_odBoxOk 21
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_8 :
    pcp012_odBoxOk 21
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_9 :
    pcp012_odBoxOk 21
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_10 :
    pcp012_odBoxOk 21
      ⟨107, 111, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_11 :
    pcp012_odBoxOk 21
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_12 :
    pcp012_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_13 :
    pcp012_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_14 :
    pcp012_odBoxOk 21
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_15 :
    pcp012_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_16 :
    pcp012_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_17 :
    pcp012_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_18 :
    pcp012_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_19 :
    pcp012_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_20 :
    pcp012_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_21 :
    pcp012_odBoxOk 21
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_22 :
    pcp012_odBoxOk 21
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_23 :
    pcp012_odBoxOk 21
      ⟨159, 167, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_24 :
    pcp012_odBoxOk 21
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_25 :
    pcp012_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od21_s0_26 :
    pcp012_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp012_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 8, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 7, 0, false⟩, ⟨97, 99, 4, 24, 6, 0, false⟩,
   ⟨99, 101, 4, 24, 6, 0, false⟩, ⟨101, 103, 4, 23, 5, 0, false⟩, ⟨103, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 107, 4, 22, 5, 0, false⟩, ⟨107, 111, 4, 22, 7, 1, false⟩, ⟨111, 115, 4, 21, 7, 0, false⟩,
   ⟨115, 119, 4, 20, 6, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩,
   ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩,
   ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 4, 0, false⟩, ⟨159, 167, 4, 9, 7, 0, false⟩,
   ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp012_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 21 48 1 192 4 44 2 pcp012_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od21_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od21_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 21
        44 2 192 4) :=
  pcp012_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp012_od21_s0_boxes rfl pcp012_od21_s0_ok

theorem pcp012_od22_s0_0 :
    pcp012_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_1 :
    pcp012_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_2 :
    pcp012_odBoxOk 22
      ⟨95, 97, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_3 :
    pcp012_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_4 :
    pcp012_odBoxOk 22
      ⟨99, 103, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_5 :
    pcp012_odBoxOk 22
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_6 :
    pcp012_odBoxOk 22
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_7 :
    pcp012_odBoxOk 22
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_8 :
    pcp012_odBoxOk 22
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_9 :
    pcp012_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_10 :
    pcp012_odBoxOk 22
      ⟨123, 131, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_11 :
    pcp012_odBoxOk 22
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_12 :
    pcp012_odBoxOk 22
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_13 :
    pcp012_odBoxOk 22
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_14 :
    pcp012_odBoxOk 22
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_15 :
    pcp012_odBoxOk 22
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_16 :
    pcp012_odBoxOk 22
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od22_s0_17 :
    pcp012_odBoxOk 22
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp012_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 4, true⟩, ⟨94, 95, 4, 25, 6, 0, false⟩, ⟨95, 97, 4, 25, 8, 0, false⟩,
   ⟨97, 99, 4, 24, 6, 0, false⟩, ⟨99, 103, 4, 24, 8, 1, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 131, 4, 18, 7, 0, false⟩, ⟨131, 139, 4, 16, 6, 0, false⟩,
   ⟨139, 147, 4, 14, 6, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩, ⟨155, 163, 4, 10, 5, 0, false⟩,
   ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩, ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp012_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 22 48 1 192 4 46 2 pcp012_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od22_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od22_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 22
        46 2 192 4) :=
  pcp012_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp012_od22_s0_boxes rfl pcp012_od22_s0_ok

theorem pcp012_od23_s0_0 :
    pcp012_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_1 :
    pcp012_odBoxOk 23
      ⟨98, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_2 :
    pcp012_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_3 :
    pcp012_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_4 :
    pcp012_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_5 :
    pcp012_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_6 :
    pcp012_odBoxOk 23
      ⟨107, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_7 :
    pcp012_odBoxOk 23
      ⟨109, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_8 :
    pcp012_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_9 :
    pcp012_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_10 :
    pcp012_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_11 :
    pcp012_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_12 :
    pcp012_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_13 :
    pcp012_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_14 :
    pcp012_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_15 :
    pcp012_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_16 :
    pcp012_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_17 :
    pcp012_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_18 :
    pcp012_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_19 :
    pcp012_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_20 :
    pcp012_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_21 :
    pcp012_odBoxOk 23
      ⟨163, 167, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_22 :
    pcp012_odBoxOk 23
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_23 :
    pcp012_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp012_od23_s0_24 :
    pcp012_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp012_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨98, 99, 4, 24, 7, 0, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩, ⟨105, 107, 4, 22, 6, 0, false⟩,
   ⟨107, 109, 4, 22, 5, 0, false⟩, ⟨109, 111, 4, 21, 5, 0, false⟩, ⟨111, 115, 4, 21, 8, 1, false⟩,
   ⟨115, 119, 4, 20, 7, 0, false⟩, ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩,
   ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩,
   ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 4, 0, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp012_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp012_pPos pcp012_pNeg pcp012_pPosCol pcp012_pNegCol
      5177 5184 13975 13985 10000 23 48 1 192 4 48 2 pcp012_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp012_od23_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp012_od23_s0 :
    OnRect 5177 5184 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp012_alpha 48 1 23
        48 2 192 4) :=
  pcp012_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp012_od23_s0_boxes rfl pcp012_od23_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
