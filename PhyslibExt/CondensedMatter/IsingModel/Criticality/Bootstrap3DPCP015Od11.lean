/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 11 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od12_s0_0 :
    pcp015_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_1 :
    pcp015_odBoxOk 12
      ⟨53, 54, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_2 :
    pcp015_odBoxOk 12
      ⟨54, 55, 4, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_3 :
    pcp015_odBoxOk 12
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_4 :
    pcp015_odBoxOk 12
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_5 :
    pcp015_odBoxOk 12
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_6 :
    pcp015_odBoxOk 12
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_7 :
    pcp015_odBoxOk 12
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_8 :
    pcp015_odBoxOk 12
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_9 :
    pcp015_odBoxOk 12
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_10 :
    pcp015_odBoxOk 12
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_11 :
    pcp015_odBoxOk 12
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_12 :
    pcp015_odBoxOk 12
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_13 :
    pcp015_odBoxOk 12
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_14 :
    pcp015_odBoxOk 12
      ⟨33, 34, 2, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_15 :
    pcp015_odBoxOk 12
      ⟨34, 35, 2, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_16 :
    pcp015_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_17 :
    pcp015_odBoxOk 12
      ⟨36, 37, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_18 :
    pcp015_odBoxOk 12
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_19 :
    pcp015_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_20 :
    pcp015_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_21 :
    pcp015_odBoxOk 12
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_22 :
    pcp015_odBoxOk 12
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_23 :
    pcp015_odBoxOk 12
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_24 :
    pcp015_odBoxOk 12
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_25 :
    pcp015_odBoxOk 12
      ⟨22, 23, 1, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_26 :
    pcp015_odBoxOk 12
      ⟨23, 24, 1, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_27 :
    pcp015_odBoxOk 12
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_28 :
    pcp015_odBoxOk 12
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_29 :
    pcp015_odBoxOk 12
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_30 :
    pcp015_odBoxOk 12
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_31 :
    pcp015_odBoxOk 12
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_32 :
    pcp015_odBoxOk 12
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_33 :
    pcp015_odBoxOk 12
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_34 :
    pcp015_odBoxOk 12
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_35 :
    pcp015_odBoxOk 12
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_36 :
    pcp015_odBoxOk 12
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_37 :
    pcp015_odBoxOk 12
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_38 :
    pcp015_odBoxOk 12
      ⟨35, 37, 1, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_39 :
    pcp015_odBoxOk 12
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_40 :
    pcp015_odBoxOk 12
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_41 :
    pcp015_odBoxOk 12
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_42 :
    pcp015_odBoxOk 12
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_43 :
    pcp015_odBoxOk 12
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od12_s0_44 :
    pcp015_odBoxOk 12
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od12_s0_boxes : List OddFastBox :=
  [⟨52, 53, 4, 35, 8, 1, true⟩, ⟨53, 54, 4, 35, 8, 1, true⟩, ⟨54, 55, 4, 35, 9, 1, false⟩,
   ⟨55, 56, 4, 35, 7, 1, false⟩, ⟨56, 57, 4, 34, 7, 1, false⟩, ⟨57, 58, 4, 34, 7, 1, false⟩,
   ⟨58, 59, 4, 34, 7, 1, false⟩, ⟨59, 60, 4, 34, 7, 1, false⟩, ⟨60, 61, 4, 33, 6, 1, false⟩,
   ⟨61, 62, 4, 33, 6, 1, false⟩, ⟨62, 63, 4, 33, 6, 1, false⟩, ⟨63, 64, 4, 33, 6, 1, false⟩,
   ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 5, 1, false⟩, ⟨33, 34, 2, 32, 8, 1, false⟩,
   ⟨34, 35, 2, 31, 7, 1, false⟩, ⟨35, 36, 2, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 6, 1, false⟩,
   ⟨37, 38, 2, 30, 6, 1, false⟩, ⟨38, 39, 2, 29, 5, 1, false⟩, ⟨39, 40, 2, 29, 5, 1, false⟩,
   ⟨40, 41, 2, 28, 6, 0, false⟩, ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩,
   ⟨43, 44, 2, 27, 5, 0, false⟩, ⟨22, 23, 1, 26, 8, 1, false⟩, ⟨23, 24, 1, 25, 6, 1, false⟩,
   ⟨24, 25, 1, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 4, 0, false⟩, ⟨34, 35, 1, 14, 4, 0, false⟩, ⟨35, 37, 1, 13, 8, 1, false⟩,
   ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp015_od12_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 12 48 1 96 2 52 4 pcp015_od12_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od12_s0_44 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od12_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 12
        52 4 96 2) :=
  pcp015_oddSeg 12 52 4 (by decide) 96 2 (by decide)
    pcp015_od12_s0_boxes rfl pcp015_od12_s0_ok

theorem pcp015_od13_s0_0 :
    pcp015_odBoxOk 13
      ⟨56, 57, 4, 34, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_1 :
    pcp015_odBoxOk 13
      ⟨57, 58, 4, 34, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_2 :
    pcp015_odBoxOk 13
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_3 :
    pcp015_odBoxOk 13
      ⟨117, 119, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_4 :
    pcp015_odBoxOk 13
      ⟨119, 121, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_5 :
    pcp015_odBoxOk 13
      ⟨121, 123, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_6 :
    pcp015_odBoxOk 13
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_7 :
    pcp015_odBoxOk 13
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_8 :
    pcp015_odBoxOk 13
      ⟨127, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_9 :
    pcp015_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_10 :
    pcp015_odBoxOk 13
      ⟨131, 135, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_11 :
    pcp015_odBoxOk 13
      ⟨135, 139, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_12 :
    pcp015_odBoxOk 13
      ⟨139, 143, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_13 :
    pcp015_odBoxOk 13
      ⟨143, 147, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_14 :
    pcp015_odBoxOk 13
      ⟨147, 151, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_15 :
    pcp015_odBoxOk 13
      ⟨151, 155, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_16 :
    pcp015_odBoxOk 13
      ⟨155, 159, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_17 :
    pcp015_odBoxOk 13
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_18 :
    pcp015_odBoxOk 13
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_19 :
    pcp015_odBoxOk 13
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_20 :
    pcp015_odBoxOk 13
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_21 :
    pcp015_odBoxOk 13
      ⟨175, 183, 8, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_22 :
    pcp015_odBoxOk 13
      ⟨183, 191, 8, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_23 :
    pcp015_odBoxOk 13
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_24 :
    pcp015_odBoxOk 13
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_25 :
    pcp015_odBoxOk 13
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_26 :
    pcp015_odBoxOk 13
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_27 :
    pcp015_odBoxOk 13
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_28 :
    pcp015_odBoxOk 13
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_29 :
    pcp015_odBoxOk 13
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_30 :
    pcp015_odBoxOk 13
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_31 :
    pcp015_odBoxOk 13
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_32 :
    pcp015_odBoxOk 13
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_33 :
    pcp015_odBoxOk 13
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_34 :
    pcp015_odBoxOk 13
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_35 :
    pcp015_odBoxOk 13
      ⟨287, 303, 8, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_36 :
    pcp015_odBoxOk 13
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_37 :
    pcp015_odBoxOk 13
      ⟨319, 335, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_38 :
    pcp015_odBoxOk 13
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_39 :
    pcp015_odBoxOk 13
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od13_s0_40 :
    pcp015_odBoxOk 13
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp015_od13_s0_boxes : List OddFastBox :=
  [⟨56, 57, 4, 34, 9, 1, true⟩, ⟨57, 58, 4, 34, 10, 1, true⟩, ⟨116, 117, 8, 34, 6, 1, false⟩,
   ⟨117, 119, 8, 34, 8, 1, false⟩, ⟨119, 121, 8, 34, 7, 1, false⟩, ⟨121, 123, 8, 33, 7, 1, false⟩,
   ⟨123, 125, 8, 33, 6, 1, false⟩, ⟨125, 127, 8, 33, 6, 1, false⟩, ⟨127, 129, 8, 33, 6, 1, false⟩,
   ⟨129, 131, 8, 32, 6, 1, false⟩, ⟨131, 135, 8, 32, 8, 1, false⟩, ⟨135, 139, 8, 32, 7, 1, false⟩,
   ⟨139, 143, 8, 31, 6, 1, false⟩, ⟨143, 147, 8, 31, 6, 1, false⟩, ⟨147, 151, 8, 30, 6, 1, false⟩,
   ⟨151, 155, 8, 30, 6, 0, false⟩, ⟨155, 159, 8, 29, 6, 0, false⟩, ⟨159, 163, 8, 29, 5, 0, false⟩,
   ⟨163, 167, 8, 28, 5, 0, false⟩, ⟨167, 171, 8, 28, 5, 0, false⟩, ⟨171, 175, 8, 27, 5, 0, false⟩,
   ⟨175, 183, 8, 27, 7, 1, false⟩, ⟨183, 191, 8, 26, 8, 0, false⟩, ⟨191, 199, 8, 25, 6, 0, false⟩,
   ⟨199, 207, 8, 24, 6, 0, false⟩, ⟨207, 215, 8, 23, 6, 0, false⟩, ⟨215, 223, 8, 22, 5, 0, false⟩,
   ⟨223, 231, 8, 21, 5, 0, false⟩, ⟨231, 239, 8, 20, 5, 0, false⟩, ⟨239, 247, 8, 19, 5, 0, false⟩,
   ⟨247, 255, 8, 18, 5, 0, false⟩, ⟨255, 263, 8, 17, 5, 0, false⟩, ⟨263, 271, 8, 16, 5, 0, false⟩,
   ⟨271, 279, 8, 15, 4, 0, false⟩, ⟨279, 287, 8, 14, 4, 0, false⟩, ⟨287, 303, 8, 13, 8, 0, false⟩,
   ⟨303, 319, 8, 11, 6, 0, false⟩, ⟨319, 335, 8, 9, 6, 0, false⟩, ⟨335, 351, 8, 7, 5, 0, false⟩,
   ⟨351, 367, 8, 5, 4, 0, false⟩, ⟨367, 384, 8, 3, 3, 0, false⟩]
theorem pcp015_od13_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 13 48 1 384 8 56 4 pcp015_od13_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od13_s0_40 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od13_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 13
        56 4 384 8) :=
  pcp015_oddSeg 13 56 4 (by decide) 384 8 (by decide)
    pcp015_od13_s0_boxes rfl pcp015_od13_s0_ok

theorem pcp015_od14_s0_0 :
    pcp015_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_1 :
    pcp015_odBoxOk 14
      ⟨61, 62, 4, 33, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_2 :
    pcp015_odBoxOk 14
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_3 :
    pcp015_odBoxOk 14
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_4 :
    pcp015_odBoxOk 14
      ⟨64, 65, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_5 :
    pcp015_odBoxOk 14
      ⟨65, 66, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_6 :
    pcp015_odBoxOk 14
      ⟨66, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_7 :
    pcp015_odBoxOk 14
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_8 :
    pcp015_odBoxOk 14
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_9 :
    pcp015_odBoxOk 14
      ⟨69, 71, 4, 31, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_10 :
    pcp015_odBoxOk 14
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_11 :
    pcp015_odBoxOk 14
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_12 :
    pcp015_odBoxOk 14
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_13 :
    pcp015_odBoxOk 14
      ⟨77, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_14 :
    pcp015_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_15 :
    pcp015_odBoxOk 14
      ⟨81, 83, 4, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_16 :
    pcp015_odBoxOk 14
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_17 :
    pcp015_odBoxOk 14
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_18 :
    pcp015_odBoxOk 14
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_19 :
    pcp015_odBoxOk 14
      ⟨89, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_20 :
    pcp015_odBoxOk 14
      ⟨93, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_21 :
    pcp015_odBoxOk 14
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_22 :
    pcp015_odBoxOk 14
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_23 :
    pcp015_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_24 :
    pcp015_odBoxOk 14
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_25 :
    pcp015_odBoxOk 14
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_26 :
    pcp015_odBoxOk 14
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_27 :
    pcp015_odBoxOk 14
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_28 :
    pcp015_odBoxOk 14
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_29 :
    pcp015_odBoxOk 14
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_30 :
    pcp015_odBoxOk 14
      ⟨133, 137, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_31 :
    pcp015_odBoxOk 14
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_32 :
    pcp015_odBoxOk 14
      ⟨141, 149, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_33 :
    pcp015_odBoxOk 14
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_34 :
    pcp015_odBoxOk 14
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_35 :
    pcp015_odBoxOk 14
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_36 :
    pcp015_odBoxOk 14
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od14_s0_37 :
    pcp015_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
def pcp015_od14_s0_boxes : List OddFastBox :=
  [⟨60, 61, 4, 33, 7, 1, true⟩, ⟨61, 62, 4, 33, 7, 1, true⟩, ⟨62, 63, 4, 33, 7, 1, false⟩,
   ⟨63, 64, 4, 33, 6, 1, false⟩, ⟨64, 65, 4, 32, 6, 1, false⟩, ⟨65, 66, 4, 32, 6, 1, false⟩,
   ⟨66, 67, 4, 32, 6, 1, false⟩, ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩,
   ⟨69, 71, 4, 31, 8, 1, false⟩, ⟨71, 73, 4, 31, 7, 1, false⟩, ⟨73, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 5, 1, false⟩,
   ⟨81, 83, 4, 28, 8, 0, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩, ⟨85, 87, 4, 27, 5, 0, false⟩,
   ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 93, 4, 26, 7, 1, false⟩, ⟨93, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 4, 0, false⟩, ⟨137, 141, 4, 14, 4, 0, false⟩, ⟨141, 149, 4, 13, 8, 0, false⟩,
   ⟨149, 157, 4, 11, 6, 0, false⟩, ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 1, false⟩]
theorem pcp015_od14_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 14 48 1 192 4 60 4 pcp015_od14_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od14_s0_37 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od14_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 14
        60 4 192 4) :=
  pcp015_oddSeg 14 60 4 (by decide) 192 4 (by decide)
    pcp015_od14_s0_boxes rfl pcp015_od14_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
